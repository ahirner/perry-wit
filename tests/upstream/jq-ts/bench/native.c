#define _POSIX_C_SOURCE 200809L
#include <jq.h>
#include <jv.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct {
    jv expr;
    jv input;
    jq_state *prepared;
} Fixture;

static double now_ms(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time)) abort();
    return time.tv_sec * 1000.0 + time.tv_nsec / 1e6;
}

static void discard_error(void *unused, jv error) {
    (void)unused;
    jv_free(error);
}

static jq_state *new_state(void) {
    jq_state *state = jq_init();
    if (!state) abort();
    jq_set_error_cb(state, discard_error, NULL);
    return state;
}

static jv evaluate(jq_state *state, jv input) {
    jq_start(state, jv_copy(input), 0);
    jv values = jv_array();
    jv next;
    while (jv_is_valid(next = jq_next(state))) values = jv_array_append(values, next);
    if (!jv_invalid_has_msg(next)) return values;
    jv_free(values);
    return jv_null();
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const int samples = atoi(argv[2]);
    jv corpus = jv_parse(argv[1]);
    if (samples < 0 || jv_get_kind(corpus) != JV_KIND_ARRAY) return 2;
    const int size = jv_array_length(jv_copy(corpus));
    Fixture *fixtures = calloc(size, sizeof(*fixtures));
    jq_state **programs = calloc(size, sizeof(*programs));
    if (!fixtures || !programs) abort();
    jq_state *source = new_state();
    int program_count = 0;
    jv indices = jv_object();
    for (int i = 0; i < size; i++) {
        jv item = jv_array_get(jv_copy(corpus), i);
        Fixture *fixture = &fixtures[i];
        fixture->expr = jv_object_get(jv_copy(item), jv_string("expr"));
        fixture->input = jv_object_get(item, jv_string("input"));
        if (samples > 0) {
            jv index = jv_object_get(jv_copy(indices), jv_copy(fixture->expr));
            if (!jv_is_valid(index)) {
                jq_state *state = new_state();
                if (!jq_compile(state, jv_string_value(fixture->expr))) jq_teardown(&state);
                programs[program_count] = state;
                index = jv_number(program_count++);
                indices = jv_object_set(indices, jv_copy(fixture->expr), jv_copy(index));
            }
            fixture->prepared = programs[(int)jv_number_value(index)];
            jv_free(index);
        }
    }
    jv_free(indices);
    jv_free(corpus);

    jv results = jv_array(), times = jv_array(), counts = jv_array();
    const int passes = samples > 0 ? samples + 2 : 1;
    for (int pass = 0; pass < passes; pass++) {
        int count = 0;
        const double start = now_ms();
        for (int i = 0; i < size; i++) {
            Fixture *fixture = &fixtures[i];
            jq_state *state = fixture->prepared;
            if (!samples && jq_compile(source, jv_string_value(fixture->expr))) state = source;
            jv values = state ? evaluate(state, fixture->input) : jv_null();
            if (jv_get_kind(values) == JV_KIND_ARRAY) count += 1 + jv_array_length(jv_copy(values));
            if (pass == 0) results = jv_array_append(results, values);
            else jv_free(values);
        }
        const double elapsed = now_ms() - start;
        if (pass >= 2) {
            times = jv_array_append(times, jv_number(elapsed));
            counts = jv_array_append(counts, jv_number(count));
        }
    }
    jv_dumpf(JV_OBJECT(jv_string("results"), results, jv_string("times"), times,
                       jv_string("counts"), counts), stdout, 0);
    for (int i = 0; i < size; i++) {
        jv_free(fixtures[i].expr);
        jv_free(fixtures[i].input);
    }
    for (int i = 0; i < program_count; i++) {
        if (programs[i]) jq_teardown(&programs[i]);
    }
    jq_teardown(&source);
    free(programs);
    free(fixtures);
    return 0;
}
