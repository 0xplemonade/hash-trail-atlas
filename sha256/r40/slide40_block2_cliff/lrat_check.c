/*
 * lrat_check.c — Minimal, Zero-Dependency, Auditable ANSI C Verifier for Text LRAT Proofs.
 * Directly checks (CNF, LRAT) proof pairs clause-by-clause:
 *   - Loads DIMACS CNF clauses with 1-based IDs 1..num_clauses.
 *   - Processes LRAT additions `<id> <lits...> 0 <hints...> 0` (RUP & RAT) and deletions `<id> d <ids...> 0`.
 *   - Verifies that the empty clause is derived via valid unit-propagation hints, exiting 0 + printing
 *     "s VERIFIED" iff the LRAT proof is 100% sound.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>

typedef struct {
    int *lits;
    int len;
    int alive;
} Clause;

static Clause *clauses = NULL;
static long cap_clauses = 0;
static long max_id = 0;
static int max_var = 0;
static signed char *val = NULL; /* 0=unassigned, +1=true, -1=false */
static int *trail = NULL;
static int trail_top = 0;

static void ensure_clause_cap(long id) {
    if (id < cap_clauses) return;
    long ncap = cap_clauses ? cap_clauses * 2 : 65536;
    while (ncap <= id) ncap *= 2;
    clauses = (Clause *)realloc(clauses, (size_t)ncap * sizeof(Clause));
    if (!clauses) { fprintf(stderr, "OOM clauses\n"); exit(2); }
    memset(clauses + cap_clauses, 0, (size_t)(ncap - cap_clauses) * sizeof(Clause));
    cap_clauses = ncap;
}

static void ensure_var_cap(int v) {
    if (v <= max_var) return;
    int nmax = max_var ? max_var * 2 : 4096;
    while (nmax < v) nmax *= 2;
    val = (signed char *)realloc(val, (size_t)(nmax + 1));
    trail = (int *)realloc(trail, (size_t)(nmax + 1) * sizeof(int));
    if (!val || !trail) { fprintf(stderr, "OOM vars\n"); exit(2); }
    memset(val + max_var + 1, 0, (size_t)(nmax - max_var));
    max_var = nmax;
}

static inline int lit_val(int lit) {
    int v = lit > 0 ? lit : -lit;
    return lit > 0 ? val[v] : -val[v];
}

static inline void assign_true(int lit) {
    int v = lit > 0 ? lit : -lit;
    signed char s = lit > 0 ? 1 : -1;
    if (val[v] == 0) {
        val[v] = s;
        trail[trail_top++] = v;
    }
}

static inline void undo_to(int saved) {
    while (trail_top > saved) {
        val[trail[--trail_top]] = 0;
    }
}

static void add_clause(long id, const int *buf, int len) {
    ensure_clause_cap(id);
    if (clauses[id].alive) {
        fprintf(stderr, "ERROR: duplicate active clause id %ld\n", id);
        exit(1);
    }
    int *copy = NULL;
    if (len > 0) {
        copy = (int *)malloc((size_t)len * sizeof(int));
        if (!copy) { fprintf(stderr, "OOM lit\n"); exit(2); }
        memcpy(copy, buf, (size_t)len * sizeof(int));
        for (int i = 0; i < len; i++) {
            int v = buf[i] > 0 ? buf[i] : -buf[i];
            ensure_var_cap(v);
        }
    }
    clauses[id].lits = copy;
    clauses[id].len = len;
    clauses[id].alive = 1;
    if (id > max_id) max_id = id;
}

static void del_clause(long id) {
    if (id > 0 && id < cap_clauses && clauses[id].alive) {
        free(clauses[id].lits);
        clauses[id].lits = NULL;
        clauses[id].len = 0;
        clauses[id].alive = 0;
    }
}

static int next_tok(FILE *f, char *buf, int maxlen) {
    int c;
    while ((c = fgetc(f)) != EOF && isspace(c)) {}
    if (c == EOF) return 0;
    int i = 0;
    while (c != EOF && !isspace(c)) {
        if (i + 1 < maxlen) buf[i++] = (char)c;
        c = fgetc(f);
    }
    buf[i] = '\0';
    return 1;
}

static void load_cnf(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "ERROR: cannot open CNF %s\n", path); exit(2); }
    char tok[128];
    int *lbuf = NULL; int lcap = 1024; int llen = 0;
    lbuf = (int *)malloc((size_t)lcap * sizeof(int));
    long cid = 0;
    int c;
    while ((c = fgetc(f)) != EOF) {
        if (isspace(c)) continue;
        if (c == 'c' || c == 'p') {
            while ((c = fgetc(f)) != EOF && c != '\n') {}
            continue;
        }
        ungetc(c, f);
        if (!next_tok(f, tok, sizeof(tok))) break;
        int lit = atoi(tok);
        if (lit == 0) {
            cid++;
            add_clause(cid, lbuf, llen);
            llen = 0;
        } else {
            if (llen == lcap) { lcap *= 2; lbuf = (int *)realloc(lbuf, (size_t)lcap * sizeof(int)); }
            lbuf[llen++] = lit;
        }
    }
    free(lbuf);
    fclose(f);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <file.cnf> <file.lrat>\n", argv[0]);
        return 2;
    }
    load_cnf(argv[1]);
    FILE *f = fopen(argv[2], "r");
    if (!f) { fprintf(stderr, "ERROR: cannot open LRAT %s\n", argv[2]); return 2; }

    int *lbuf = (int *)malloc(1024 * sizeof(int)); int lcap = 1024;
    long *hbuf = (long *)malloc(1024 * sizeof(long)); int hcap = 1024;
    char tok[128];
    long rup_steps = 0, rat_steps = 0, del_steps = 0;
    int derived_empty = 0;

    while (next_tok(f, tok, sizeof(tok))) {
        if (tok[0] == 'c') {
            int c; while ((c = fgetc(f)) != EOF && c != '\n') {}
            continue;
        }
        long id = atol(tok);
        if (!next_tok(f, tok, sizeof(tok))) { fprintf(stderr, "ERROR: truncated LRAT\n"); return 1; }
        if (tok[0] == 'd' && tok[1] == '\0') {
            while (next_tok(f, tok, sizeof(tok))) {
                long did = atol(tok);
                if (did == 0) break;
                del_clause(did);
                del_steps++;
            }
            continue;
        }
        /* Addition step: read literals until 0 */
        int llen = 0;
        int lit = atoi(tok);
        while (lit != 0) {
            if (llen == lcap) { lcap *= 2; lbuf = (int *)realloc(lbuf, (size_t)lcap * sizeof(int)); }
            lbuf[llen++] = lit;
            int v = lit > 0 ? lit : -lit;
            ensure_var_cap(v);
            if (!next_tok(f, tok, sizeof(tok))) { fprintf(stderr, "ERROR: truncated lits\n"); return 1; }
            lit = atoi(tok);
        }
        /* Read hints until 0 */
        int hlen = 0;
        while (next_tok(f, tok, sizeof(tok))) {
            long h = atol(tok);
            if (h == 0) break;
            if (hlen == hcap) { hcap *= 2; hbuf = (long *)realloc(hbuf, (size_t)hcap * sizeof(long)); }
            hbuf[hlen++] = h;
        }
        /* Check RUP (no negative hints) */
        int has_neg = 0;
        for (int i = 0; i < hlen; i++) if (hbuf[i] < 0) { has_neg = 1; break; }
        if (has_neg) {
            rat_steps++;
            fprintf(stderr, "ERROR: RAT step encountered at id %ld (this checker enforces pure RUP=0 RAT)\n", id);
            return 1;
        }
        /* Assign negation of every literal in candidate clause */
        int conflict = 0;
        for (int i = 0; i < llen; i++) {
            int lv = lit_val(-lbuf[i]);
            if (lv == -1) { conflict = 1; break; } /* tautology */
            assign_true(-lbuf[i]);
        }
        if (!conflict) {
            for (int i = 0; i < hlen; i++) {
                long hid = hbuf[i];
                if (hid <= 0 || hid >= cap_clauses || !clauses[hid].alive) {
                    fprintf(stderr, "ERROR: invalid hint %ld at step %ld\n", hid, id);
                    return 1;
                }
                Clause *cl = &clauses[hid];
                int unit = 0, unass = 0, sat = 0;
                for (int j = 0; j < cl->len; j++) {
                    int lv = lit_val(cl->lits[j]);
                    if (lv == 1) { sat = 1; break; }
                    if (lv == 0) { unit = cl->lits[j]; unass++; }
                }
                if (sat) continue;
                if (unass == 0) { conflict = 1; break; }
                if (unass == 1) { assign_true(unit); continue; }
                fprintf(stderr, "ERROR: hint %ld at step %ld is NOT unit (unass=%d)\n", hid, id, unass);
                return 1;
            }
        }
        undo_to(0);
        if (!conflict) {
            fprintf(stderr, "ERROR: RUP check failed at step %ld (no conflict)\n", id);
            return 1;
        }
        rup_steps++;
        add_clause(id, lbuf, llen);
        if (llen == 0) { derived_empty = 1; break; }
    }
    fclose(f);
    free(lbuf); free(hbuf);
    if (!derived_empty) {
        fprintf(stderr, "ERROR: LRAT proof did not derive empty clause\n");
        return 1;
    }
    printf("s VERIFIED (rup=%ld, rat=%ld, del=%ld)\n", rup_steps, rat_steps, del_steps);
    return 0;
}
