//! Well-typed programs over immutable records and effectful calls, reproducible from a seed.
use std::fmt::Write;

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

type Scope = Vec<(String, Type)>;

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
        for (name, root) in scope {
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

    fn body(&mut self, result: &Type, mut scope: Scope, depth: usize) -> String {
        let mut text = String::new();
        for _ in 0..self.below(4) {
            let ty = self.ty(2);
            let value = self.expression(&ty, &scope, 2);
            let name = format!("v{}", self.locals);
            self.locals += 1;
            let annotation = if self.chance(35) {
                format!(": {}", self.annotation(&ty))
            } else {
                String::new()
            };
            write!(text, "const {name}{annotation} = {value}; ").unwrap();
            scope.push((name, ty));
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
    let mut scope = ["p0", "p1", "p2"].map(|p| (p.into(), Type::Bit)).to_vec();
    scope.push(("n".into(), Type::Number));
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
