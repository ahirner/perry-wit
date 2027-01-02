//! Well-typed programs over records, closures, writes and effectful calls, reproducible from a seed.
#[derive(Clone, PartialEq)]
enum Type {
    Bit,
    Number,
    Record(Vec<(&'static str, Type)>),
}

const NAMES: [&str; 8] = ["a", "b", "left", "right", "x", "value", "y", "first"];

struct Generator {
    state: u64,
    locals: usize,
}

#[derive(Clone)]
struct Scope {
    values: Vec<(String, Type)>,
    variables: Vec<(String, Type)>,
    /// Closures from a number to a number.
    closures: Vec<String>,
}

impl Generator {
    fn below(&mut self, n: usize) -> usize {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 33) as usize % n
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn shuffled<T>(&mut self, mut items: Vec<T>) -> Vec<T> {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
        items
    }

    fn ty(&mut self, depth: usize) -> Type {
        if depth == 0 || self.chance(45) {
            return [Type::Bit, Type::Number][self.below(2)].clone();
        }
        let count = if self.chance(10) {
            0
        } else {
            1 + self.below(3)
        };
        let mut names = self.shuffled(NAMES.to_vec());
        names.truncate(count);
        Type::Record(names.into_iter().map(|k| (k, self.ty(depth - 1))).collect())
    }

    fn annotation(&mut self, ty: &Type) -> String {
        match ty {
            Type::Bit => "boolean".into(),
            Type::Number => "number".into(),
            Type::Record(fields) => {
                let fields: Vec<_> = self
                    .shuffled(fields.iter().collect())
                    .into_iter()
                    .map(|(k, ty)| format!("{k}: {}", self.annotation(ty)))
                    .collect();
                format!("{{ {} }}", fields.join("; "))
            }
        }
    }

    fn record(&mut self, fields: &[(&str, Type)], scope: &Scope, depth: usize) -> String {
        let fields: Vec<_> = self
            .shuffled(fields.iter().collect())
            .into_iter()
            .map(|(k, ty)| format!("{k}: {}", self.expression(ty, scope, depth)))
            .collect();
        format!("{{ {} }}", fields.join(", "))
    }

    fn expression(&mut self, ty: &Type, scope: &Scope, depth: usize) -> String {
        let mut places = Vec::new();
        for (name, root) in &scope.values {
            collect_places(name.clone(), root, ty, &mut places);
        }
        let inner = depth.saturating_sub(1);
        match self.below(100) {
            0..45 if !places.is_empty() => places.swap_remove(self.below(places.len())),
            45..62 if depth > 0 => format!(
                "({} ? {} : {})",
                self.expression(&Type::Bit, scope, inner),
                self.expression(ty, scope, inner),
                self.expression(ty, scope, inner)
            ),
            62..72 if depth > 0 => {
                let names = self.shuffled(NAMES.to_vec());
                let fields = [(names[0], ty.clone()), (names[1], Type::Bit)];
                format!("{}.{}", self.record(&fields, scope, inner), names[0])
            }
            72..92 if depth > 0 && !matches!(ty, Type::Record(_)) => {
                self.operation(ty, scope, inner)
            }
            _ => match ty {
                Type::Bit => ["true", "false"][self.below(2)].into(),
                Type::Number => self.below(4).to_string(),
                Type::Record(fields) => self.record(fields, scope, inner),
            },
        }
    }

    fn operation(&mut self, ty: &Type, scope: &Scope, depth: usize) -> String {
        let n = |g: &mut Self| g.expression(&Type::Number, scope, depth);
        if *ty == Type::Number && !scope.closures.is_empty() && self.chance(40) {
            let closure = &scope.closures[self.below(scope.closures.len())];
            return format!("{closure}({})", n(self));
        }
        let (a, b) = (n(self), n(self));
        match (ty, self.below(7)) {
            (Type::Bit, 5) => format!(
                "!second({a}, {})",
                self.expression(&Type::Bit, scope, depth)
            ),
            (Type::Bit, 6) => format!("deny({b})"),
            (_, 5) => format!("second({}, {b})", self.expression(&Type::Bit, scope, depth)),
            (_, 6) => format!("choose({})", self.expression(&Type::Bit, scope, depth)),
            (Type::Bit, 0) => format!("!{}", self.expression(&Type::Bit, scope, depth)),
            (Type::Bit, 1) => format!("odd({a})"),
            (Type::Bit, 2) => format!("!{a}"),
            (Type::Bit, _) => format!("({a} {} {b})", ["<", ">=", "===", "!=="][self.below(4)]),
            (_, 0 | 1) => format!("next({a})"),
            (_, 2) => format!("(-{a})"),
            _ => format!("({a} {} {b})", ["+", "-", "*"][self.below(3)]),
        }
    }

    fn fresh(&mut self) -> String {
        self.locals += 1;
        format!("v{}", self.locals)
    }

    fn variable(name: &str, ty: &Type, scope: &mut Scope) {
        scope.variables.push((name.to_owned(), ty.clone()));
        scope.values.push((name.to_owned(), ty.clone()));
    }

    fn call(&mut self, closure: &str, scope: &Scope) -> String {
        let argument = self.expression(&Type::Number, scope, 1);
        format!("{closure}({argument}); ")
    }

    /// A closure that can capture a variable before its declaration.
    fn closure(&mut self, scope: &mut Scope) -> String {
        let name = self.fresh();
        let mut inner = scope.clone();
        inner.values.push(("x".into(), Type::Number));
        let late = self.chance(40).then(|| self.fresh());
        if let Some(late) = &late {
            Self::variable(late, &Type::Number, &mut inner);
        }
        let write = if self.chance(50) {
            self.write(&inner)
        } else {
            String::new()
        };
        let result = self.expression(&Type::Number, &inner, 1);
        let mut text =
            format!("const {name} = (x: number): number => {{ {write}return {result}; }}; ");
        if let Some(late) = late {
            if self.chance(20) {
                text += &self.call(&name, scope);
            }
            let value = self.expression(&Type::Number, scope, 1);
            text += &format!("let {late}: number = {value}; ");
            Self::variable(&late, &Type::Number, scope);
        }
        if self.chance(80) {
            text += &self.call(&name, scope);
            scope.closures.push(name);
        }
        text
    }

    fn declaration(&mut self, scope: &mut Scope) -> String {
        if self.chance(20) {
            return self.closure(scope);
        }
        let name = self.fresh();
        let ty = self.ty(2);
        let value = self.expression(&ty, scope, 2);
        let annotation = if self.chance(35) {
            format!(": {}", self.annotation(&ty))
        } else {
            String::new()
        };
        let keyword = if self.chance(30) { "let" } else { "const" };
        if keyword == "let" {
            Self::variable(&name, &ty, scope);
        } else {
            scope.values.push((name.clone(), ty));
        }
        format!("{keyword} {name}{annotation} = {value}; ")
    }

    /// Assign a variable or a property that other names can share.
    fn write(&mut self, scope: &Scope) -> String {
        let mut places = scope.variables.clone();
        for (name, root) in &scope.values {
            for ty in [Type::Bit, Type::Number] {
                let mut found = Vec::new();
                collect_places(name.clone(), root, &ty, &mut found);
                let properties = found.into_iter().filter(|place| place.contains('.'));
                places.extend(properties.map(|place| (place, ty.clone())));
            }
        }
        if places.is_empty() {
            return String::new();
        }
        let (place, ty) = places.swap_remove(self.below(places.len()));
        format!("{place} = {}; ", self.expression(&ty, scope, 1))
    }

    fn body(&mut self, result: &Type, mut scope: Scope, depth: usize) -> String {
        let mut text = String::new();
        for _ in 0..self.below(5) {
            text += &match self.below(10) {
                0..6 => self.declaration(&mut scope),
                6..8 => self.write(&scope),
                _ => {
                    let test = self.expression(&Type::Bit, &scope, 1);
                    let (then, other) = (self.write(&scope), self.write(&scope));
                    format!("if ({test}) {{ {then}}} else {{ {other}}} ")
                }
            };
        }
        if depth == 0 || self.chance(55) {
            let value = self.expression(result, &scope, 2);
            return text + &format!("return {value};");
        }
        let test = self.expression(&Type::Bit, &scope, 1);
        let then = self.body(result, scope.clone(), depth - 1);
        let other = self.body(result, scope, depth - 1);
        text + &if self.chance(50) {
            format!("if ({test}) {{ {then} }} else {{ {other} }}")
        } else {
            format!("if ({test}) {{ {then} }} {other}")
        }
    }
}

fn collect_places(place: String, root: &Type, wanted: &Type, out: &mut Vec<String>) {
    if let Type::Record(fields) = root {
        for (k, ty) in fields {
            collect_places(format!("{place}.{k}"), ty, wanted, out);
        }
    }
    if root == wanted {
        out.push(place);
    }
}

pub(crate) const PROGRAMS: u64 = 2000;

/// Functions that [program] calls. A typed one changes `trace` and the others are specialized.
pub(crate) const CALLEES: &str = "let trace = 0;
function next(n: number): number { trace = (trace * 3 + n) % 1000; return trace % 7 - 2; }
function odd(n: number): boolean { trace = trace + 1; return n % 2 !== 0; }
function second(_, x) { return x; }
function choose(x): number { return x ? 1 : 2; }
function deny(x): boolean { return !x; }";

/// A function of three Boolean parameters and one number.
pub(crate) fn program(name: &str, seed: u64) -> String {
    let mut g = Generator {
        state: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
        locals: 0,
    };
    let mut values = ["p0", "p1", "p2"].map(|p| (p.into(), Type::Bit)).to_vec();
    values.push(("n".into(), Type::Number));
    let scope = Scope {
        values,
        variables: Vec::new(),
        closures: Vec::new(),
    };
    let result = g.ty(2);
    let annotation = if g.chance(40) {
        format!(": {}", g.annotation(&result))
    } else {
        String::new()
    };
    let body = g.body(&result, scope, 2);
    format!(
        "function {name}(p0: boolean, p1: boolean, p2: boolean, n: number){annotation} {{ {body} }}"
    )
}
