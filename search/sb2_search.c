/* sb2_search.c -- exhaustive search behind the hypothesis SB2 for abstract hyperplane sections.

   Setting.  H = F_2^6; nonzero vectors are the points 1..63 (bit i = coordinate i).  An abstract
   hyperplane section (Kurz, arXiv:2611.30333, Definition 3.1) is a set of planes (3-subspaces,
   7 points each) such that every point lies on exactly five planes and two planes share at most
   one point.  A point p is a focal point if the five planes through p lie in a hyperplane G(p);
   they then cover G(p) and meet only in p.

   SB2.  In every abstract section, a list of at least 10 distinct focal points that spans H has
   at most 11 entries, and some nonzero linear functional takes the value 1 on at most two of
   them.

   Reduction (Kurz, Lemmas 5.1 and 5.3).  For focal p let a_p be the functional with kernel G(p).
   Then a_p(q) = a_q(p) and a_p(p) = 0, so a spanning list of focal points defines an alternating
   form B on H with G(p) = p^perp; its radical contains no focal point and has dimension 0 or 2.
   Distinct focal points have distinct normals, so rank 2 would allow at most 3 of them; with at
   least 10 the rank is 6 or 4.  All alternating forms of one rank are equivalent under GL(6,2),
   so B can be fixed: rank 6: the standard symplectic form; rank 4: radical <16,32>, form
   e0<->e2, e1<->e3.  If a spanning list has 12 or more entries, it contains a spanning sublist of
   exactly 12 (a basis plus any other entries).  So SB2 fails exactly when, for one of the two
   forms, a spanning list of 12 focal points, or a spanning list of 10 or 11 focal points without
   a functional that is 1 on at most two of them, extends to a section.

   Search.  A vertex is a point p outside the radical together with five planes through p that
   cover p^perp and pairwise meet only in p (a line spread of p^perp/p; 56 per point).  Two
   vertices (p,S), (q,T) are compatible if p != q, p + q is not in the radical (equal normals),
   two distinct planes of S and T never share a line, and every plane of T through p lies in S
   and every plane of S through q lies in T.  A list of focal points of a section, each with its
   five planes, is a clique of compatible vertices.  Let G be the group of linear maps preserving
   B.  Up to G, a clique contains the representative r of the vertex orbit of smallest index that
   meets it, and, up to the stabilizer of r, the representative of the smallest stabilizer orbit
   that meets the rest; the remaining vertices lie in orbits of index at least these.  Every
   spanning clique of 10, 11 or 12 vertices found this way is tested for completion to a section:
   all completions are enumerated (every point on exactly five planes, no shared line).

   Usage:   sb2_search 6 | sb2_search 4
            sb2_search 4 --control FILE     check one known section (45 lines of 7 points)
            sb2_search 4 --weaken           drop the no-shared-line condition from compatibility (test)
            sb2_search 4 --claim-size 10    test the stronger, false claim "at most 10 entries"
            sb2_search 4 --claim-ones 1     test the stronger, false claim "1 on at most one entry"
   Exit code 0 when the claim (by default SB2) holds for the form, 1 when it fails, 2 on a failed
   control or bad input.  The last compatibility condition follows from the one before it (a
   plane of T through p lies in q^perp and contains the line pq, which also lies in the plane of
   S through q), and so does the condition on the radical (p + q in the radical gives p^perp =
   q^perp, and two spreads of one hyperplane share a line); both are kept as checks.

   Build:   gcc -O2 -o sb2_search sb2_search.c          (C99, GCC or Clang builtins)        */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint64_t u64;
#define NPL 1395                    /* planes of PG(5,2) */
#define NLN 651                     /* lines of PG(5,2) */
#define LW 11                       /* 64-bit words for a line set */
#define PW 22                       /* 64-bit words for a plane set */
#define MAXV 3600

static int rows[6];                 /* B(e_i, .) as a functional */
static int B(int x, int y) { int f = 0; for (int i = 0; i < 6; i++) if (x >> i & 1) f ^= rows[i]; return __builtin_parity(f & y); }
static int inRad[64];

static int NP; static u64 pmask[NPL]; static int plines[NPL][7];
static int lineId[64][64];
static int nthrough[64]; static int through[64][155];

static int NV; static int vp[MAXV]; static int vb[MAXV][5];
static int vstart[64], vcount[64];
static u64 *adj; static int AW;
static int isadj(int a, int b) { return adj[(size_t)a * AW + (b >> 6)] >> (b & 63) & 1; }

static int cmpu64(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? -1 : x > y; }
static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static int planeOf(u64 m) { int lo = 0, hi = NP - 1; while (lo <= hi) { int md = (lo + hi) / 2; if (pmask[md] == m) return md; if (pmask[md] < m) lo = md + 1; else hi = md - 1; } return -1; }
static int vertexOf(int p, const int *bl) {      /* bl sorted */
  for (int v = vstart[p]; v < vstart[p] + vcount[p]; v++) if (!memcmp(vb[v], bl, sizeof vb[v])) return v;
  return -1;
}
static int span(const int *pts, int n) { int b[6] = {0}, r = 0; for (int k = 0; k < n; k++) { int x = pts[k]; for (int i = 5; i >= 0; i--) if (x >> i & 1) { if (!b[i]) { b[i] = x; r++; break; } x ^= b[i]; } } return r; }
static void die(const char *m) { fprintf(stderr, "error: %s\n", m); exit(2); }

/* ---------------- linear maps ---------------- */
static int app(const int *g, int x) { int y = 0; for (int i = 0; i < 6; i++) if (x >> i & 1) y ^= g[i]; return y; }
static int vimage(const int *g, int v) {
  int bl[5];
  for (int i = 0; i < 5; i++) { u64 m = pmask[vb[v][i]], im = 0; while (m) { int x = __builtin_ctzll(m); m &= m - 1; im |= 1ULL << app(g, x); } bl[i] = planeOf(im); }
  qsort(bl, 5, sizeof(int), cmpint);
  return vertexOf(app(g, vp[v]), bl);
}
static int uf[MAXV]; static int ufind(int x) { while (uf[x] != x) x = uf[x] = uf[uf[x]]; return x; }

/* ---------------- completion search ---------------- */
static int cnt[64]; static u64 usedL[LW], chosen[PW], excl[PW];
static long long nodes, maxNodes, aborted;
static int planeOK(int P) {
  if ((chosen[P >> 6] | excl[P >> 6]) >> (P & 63) & 1) return 0;
  for (u64 m = pmask[P]; m; m &= m - 1) if (cnt[__builtin_ctzll(m)] >= 5) return 0;
  for (int i = 0; i < 7; i++) { int l = plines[P][i]; if (usedL[l >> 6] >> (l & 63) & 1) return 0; }
  return 1;
}
static void toggle(int P, int s) {
  for (u64 m = pmask[P]; m; m &= m - 1) cnt[__builtin_ctzll(m)] += s;
  for (int i = 0; i < 7; i++) { int l = plines[P][i]; usedL[l >> 6] ^= 1ULL << (l & 63); }
  chosen[P >> 6] ^= 1ULL << (P & 63);
}

/* statistics of completed sections */
typedef struct { u64 h1, h2; } Key;
static Key *seen; static size_t nseen, capSeen;
static long long completions, focalHist[64];
static char wdist[64][96]; static long long wcount[64]; static int nw;
static int ctrlMode; static u64 ctrlSet[PW]; static int ctrlFound;
static void section_found(void) {
  completions++;
  if (ctrlMode && !memcmp(chosen, ctrlSet, sizeof chosen)) ctrlFound = 1;
  u64 h1 = 1469598103934665603ULL, h2 = 7; for (int w = 0; w < PW; w++) { h1 = (h1 ^ chosen[w]) * 1099511628211ULL; h2 = h2 * 31 + chosen[w] * 0x9E3779B97F4A7C15ULL; }
  int dup = 0; for (size_t i = 0; i < nseen; i++) if (seen[i].h1 == h1 && seen[i].h2 == h2) { dup = 1; break; }
  if (!dup) { if (nseen == capSeen) { capSeen = capSeen ? 2 * capSeen : 64; seen = realloc(seen, capSeen * sizeof *seen); if (!seen) die("memory"); } seen[nseen].h1 = h1; seen[nseen].h2 = h2; nseen++; }
  int foc[64], nf = 0;                            /* focal points of the completed section */
  for (int f = 1; f < 64; f++) {
    u64 meet = ~0ULL; int nb = 0;
    for (int P = 0; P < NP; P++) if (chosen[P >> 6] >> (P & 63) & 1) {
      int in = 1; for (u64 m = pmask[P]; m; m &= m - 1) if (__builtin_parity(f & __builtin_ctzll(m))) { in = 0; break; }
      if (in) { meet &= pmask[P]; nb++; }
    }
    if (nb != 5) die("a completed section has a five-subspace without five planes");
    meet &= ~1ULL; if (meet) foc[nf++] = __builtin_ctzll(meet);
  }
  focalHist[nf]++;
  int h[64] = {0}; for (int f = 1; f < 64; f++) { int c = 0; for (int i = 0; i < nf; i++) c += __builtin_parity(f & foc[i]); h[c]++; }
  char buf[96]; int o = 0; for (int c = 1; c <= nf && o < 80; c++) if (h[c]) o += snprintf(buf + o, sizeof buf - o, "%s%d:%d", o ? " " : "", c, h[c]);
  for (int i = 0; i < nw; i++) if (!strcmp(wdist[i], buf)) { wcount[i]++; return; }
  if (nw < 64) { strcpy(wdist[nw], buf); wcount[nw++] = 1; }
}
/* enumerate all completions of the current partial section */
static void complete(void) {
  if (maxNodes && nodes >= maxNodes) { aborted++; return; }
  nodes++;
  int best = -1, bestc = 1 << 30, any = 0;
  for (int x = 1; x < 64; x++) {
    if (cnt[x] >= 5) continue;
    any = 1; int c = 0;
    for (int i = 0; i < nthrough[x]; i++) c += planeOK(through[x][i]);
    if (c < 5 - cnt[x]) return;
    if (c < bestc) { bestc = c; best = x; }
  }
  if (!any) { section_found(); return; }
  int lst[155], n = 0;
  for (int i = 0; i < nthrough[best]; i++) if (planeOK(through[best][i])) lst[n++] = through[best][i];
  for (int i = 0; i < n; i++) {                   /* branch on the planes through best; a plane    */
    toggle(lst[i], 1); complete(); toggle(lst[i], -1);   /* tried here is excluded in later branches */
    excl[lst[i] >> 6] |= 1ULL << (lst[i] & 63);
  }
  for (int i = 0; i < n; i++) excl[lst[i] >> 6] &= ~(1ULL << (lst[i] & 63));
}

/* ---------------- clique search ---------------- */
static int cl[16], ncl, bref[NPL], ccnt[64];
static long long nClique[13], nSpan[13], nFuncFail[13], nCompleted[13], nViol[13], nComp[13];
static int pushV(int v) {
  int ok = 1;
  for (int i = 0; i < 5; i++) { int P = vb[v][i]; if (bref[P]++ == 0) for (u64 m = pmask[P]; m; m &= m - 1) if (++ccnt[__builtin_ctzll(m)] > 5) ok = 0; }
  return ok;
}
static void popV(int v) {
  for (int i = 0; i < 5; i++) { int P = vb[v][i]; if (--bref[P] == 0) for (u64 m = pmask[P]; m; m &= m - 1) --ccnt[__builtin_ctzll(m)]; }
}
static int claimSize = 11, claimOnes = 2;
static int funcOK(const int *pts, int m) {
  for (int f = 1; f < 64; f++) { int c = 0; for (int i = 0; i < m; i++) c += __builtin_parity(f & pts[i]); if (c <= claimOnes) return 1; }
  return 0;
}
static long long run_completion(void) {        /* from the planes of the current clique */
  memset(cnt, 0, sizeof cnt); memset(usedL, 0, sizeof usedL); memset(chosen, 0, sizeof chosen); memset(excl, 0, sizeof excl);
  for (int P = 0; P < NP; P++) if (bref[P]) {      /* a clique whose planes share a line has no completion */
    for (int i = 0; i < 7; i++) { int l = plines[P][i]; if (usedL[l >> 6] >> (l & 63) & 1) return 0; }
    toggle(P, 1);
  }
  long long before = completions; nodes = 0; complete();
  return completions - before;
}
static void evaluate(void) {
  int m = ncl, pts[16];
  for (int i = 0; i < m; i++) pts[i] = vp[cl[i]];
  nClique[m]++;
  if (span(pts, m) < 6) return;
  nSpan[m]++;
  int fo = m <= 11 && funcOK(pts, m);
  if (!fo && m <= 11) nFuncFail[m]++;
  long long c = run_completion();
  nComp[m] += c;
  if (c) { nCompleted[m]++; if (m > claimSize || !fo) nViol[m]++; }
}
static void dfs(u64 *cand) {
  if (ncl >= 10) evaluate();
  if (ncl >= 12) return;
  int tot = 0; for (int w = 0; w < AW; w++) tot += __builtin_popcountll(cand[w]);
  if (ncl + tot < 10) return;
  u64 *nx = cand + AW;
  for (int w = 0; w < AW; w++) for (u64 m = cand[w]; m; m &= m - 1) {
    int b = __builtin_ctzll(m), v = w * 64 + b;
    if (pushV(v)) {
      cl[ncl++] = v;
      for (int k = 0; k < AW; k++) nx[k] = 0;
      for (int k = w; k < AW; k++) { u64 c = cand[k] & adj[(size_t)v * AW + k]; if (k == w) c &= b == 63 ? 0 : ~0ULL << (b + 1); nx[k] = c; }
      dfs(nx);
      ncl--;
    }
    popV(v);
  }
}

/* ---------------- control: a known section ---------------- */
static int control(const char *file) {
  FILE *f = fopen(file, "r"); if (!f) die("cannot open the control file");
  int blk[45]; memset(ctrlSet, 0, sizeof ctrlSet);
  for (int i = 0; i < 45; i++) { u64 m = 0; for (int j = 0; j < 7; j++) { int x; if (fscanf(f, "%d", &x) != 1 || x < 1 || x > 63) die("control file: 45 lines of 7 points"); m |= 1ULL << x; }
    blk[i] = planeOf(m); if (blk[i] < 0) die("control file: a line is not a plane"); ctrlSet[blk[i] >> 6] |= 1ULL << (blk[i] & 63); }
  fclose(f);
  int deg[64] = {0}; for (int i = 0; i < 45; i++) { for (u64 m = pmask[blk[i]]; m; m &= m - 1) deg[__builtin_ctzll(m)]++; for (int j = 0; j < i; j++) if (__builtin_popcountll(pmask[blk[i]] & pmask[blk[j]]) > 1) die("control: two planes share a line"); }
  for (int x = 1; x < 64; x++) if (deg[x] != 5) die("control: a point is not on five planes");
  int foc[64], nf = 0;
  memset(bref, 0, sizeof bref); memset(ccnt, 0, sizeof ccnt); ncl = 0;
  for (int p = 1; p < 64; p++) {
    int bl[5], k = 0; u64 cover = 0;
    for (int i = 0; i < 45; i++) if (pmask[blk[i]] >> p & 1) { bl[k++] = blk[i]; cover |= pmask[blk[i]]; }
    int isFocal = 1; for (int x = 1; x < 64; x++) if ((cover >> x & 1) != !B(p, x)) isFocal = 0;
    if (!isFocal) continue;                       /* the planes through p cover exactly p^perp */
    qsort(bl, 5, sizeof(int), cmpint);
    int v = vertexOf(p, bl); if (v < 0) die("control: a focal point is not a vertex");
    foc[nf++] = p; cl[ncl++] = v; pushV(v);
  }
  printf("control: section with %d focal points whose planes cover p^perp for this form, span dimension %d\n", nf, span(foc, nf));
  for (int i = 0; i < ncl; i++) for (int j = 0; j < i; j++) if (!isadj(cl[i], cl[j])) die("control: two focal vertices are not compatible");
  ctrlMode = 1; long long c = run_completion();
  printf("control: completions of its %d focal vertices %lld, the section itself found: %s\n", ncl, c, ctrlFound ? "yes" : "no");
  if (!ctrlFound || nf < 10) { printf("CONTROL FAILED\n"); return 2; }
  printf("CONTROL OK\n"); return 0;
}

int main(int argc, char **argv) {
  int rk = 0, weaken = 0; const char *ctrl = NULL;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--weaken")) weaken = 1;
    else if (!strcmp(argv[i], "--control") && i + 1 < argc) ctrl = argv[++i];
    else if (!strcmp(argv[i], "--max-nodes") && i + 1 < argc) maxNodes = atoll(argv[++i]);
    else if (!strcmp(argv[i], "--claim-size") && i + 1 < argc) claimSize = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--claim-ones") && i + 1 < argc) claimOnes = atoi(argv[++i]);
    else if (!strcmp(argv[i], "4") || !strcmp(argv[i], "6")) rk = atoi(argv[i]);
    else die("usage: sb2_search 4|6 [--control FILE] [--weaken] [--claim-size N] [--claim-ones K] [--max-nodes N]");
  }
  if (!rk) die("usage: sb2_search 4|6 [--control FILE] [--weaken] [--claim-size N] [--claim-ones K] [--max-nodes N]");
  setvbuf(stdout, NULL, _IOLBF, 0);
  static const int r6[6] = {2, 1, 8, 4, 32, 16}, r4[6] = {4, 8, 1, 2, 0, 0};
  memcpy(rows, rk == 6 ? r6 : r4, sizeof rows);
  int nrad = 0;
  for (int x = 1; x < 64; x++) { inRad[x] = 1; for (int y = 1; y < 64; y++) { if (B(x, y) != B(y, x)) die("form not symmetric"); if (B(x, y)) inRad[x] = 0; } if (B(x, x)) die("form not alternating"); nrad += inRad[x]; }
  printf("form: rank %d, radical points %d%s\n", rk, nrad, weaken ? "  [TEST: no-shared-line condition dropped from compatibility]" : "");
  if (claimSize != 11 || claimOnes != 2) printf("claim tested: at most %d entries, a functional 1 on at most %d of them  [TEST: not SB2]\n", claimSize, claimOnes);

  /* lines and planes */
  int nl = 0; memset(lineId, -1, sizeof lineId);
  for (int x = 1; x < 64; x++) for (int y = x + 1; y < 64; y++) if (lineId[x][y] < 0) { int z = x ^ y; lineId[x][y] = lineId[y][x] = lineId[x][z] = lineId[z][x] = lineId[y][z] = lineId[z][y] = nl++; }
  static u64 tmp[63 * 62 * 60]; int nt = 0;
  for (int a = 1; a < 64; a++) for (int b = a + 1; b < 64; b++) for (int c = 1; c < 64; c++) {
    if (c == a || c == b || c == (a ^ b)) continue;
    int s[7] = {a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c}; u64 m = 0; for (int i = 0; i < 7; i++) m |= 1ULL << s[i]; tmp[nt++] = m;
  }
  qsort(tmp, nt, sizeof(u64), cmpu64);
  for (int i = 0; i < nt; i++) if (!NP || tmp[i] != pmask[NP - 1]) { if (NP == NPL) die("too many planes"); pmask[NP++] = tmp[i]; }
  if (nl != NLN || NP != NPL) die("wrong number of lines or planes");
  for (int P = 0; P < NP; P++) {
    int pt[7], k = 0, n = 0; for (u64 m = pmask[P]; m; m &= m - 1) pt[k++] = __builtin_ctzll(m);
    for (int i = 0; i < 7; i++) for (int j = i + 1; j < 7; j++) { int l = lineId[pt[i]][pt[j]], dup = 0; for (int q = 0; q < n; q++) dup |= plines[P][q] == l; if (!dup) { if (n == 7) die("plane lines"); plines[P][n++] = l; } }
    if (n != 7) die("plane lines");
    for (int i = 0; i < 7; i++) through[pt[i]][nthrough[pt[i]]++] = P;
  }

  /* vertices: a point outside the radical with a line spread of p^perp/p */
  for (int p = 1; p < 64; p++) {
    vstart[p] = NV; vcount[p] = 0; if (inRad[p]) continue;
    u64 perp = 0; for (int x = 1; x < 64; x++) if (!B(p, x)) perp |= 1ULL << x;
    int cp[64], n = 0; for (int i = 0; i < nthrough[p]; i++) if (!(pmask[through[p][i]] & ~perp)) cp[n++] = through[p][i];
    if (n != 35) die("planes through p in p^perp");
    int s[5];
    #define MEET1(a, b) (__builtin_popcountll(pmask[cp[a]] & pmask[cp[b]]) == 1)
    for (s[0] = 0; s[0] < n; s[0]++) for (s[1] = s[0] + 1; s[1] < n; s[1]++) if (MEET1(s[0], s[1]))
    for (s[2] = s[1] + 1; s[2] < n; s[2]++) if (MEET1(s[0], s[2]) && MEET1(s[1], s[2]))
    for (s[3] = s[2] + 1; s[3] < n; s[3]++) if (MEET1(s[0], s[3]) && MEET1(s[1], s[3]) && MEET1(s[2], s[3]))
    for (s[4] = s[3] + 1; s[4] < n; s[4]++) if (MEET1(s[0], s[4]) && MEET1(s[1], s[4]) && MEET1(s[2], s[4]) && MEET1(s[3], s[4])) {
      if (NV == MAXV) die("too many vertices");
      vp[NV] = p; for (int i = 0; i < 5; i++) vb[NV][i] = cp[s[i]];
      qsort(vb[NV], 5, sizeof(int), cmpint); NV++; vcount[p]++;
    }
    if (vcount[p] != 56) die("spreads per point");
  }

  /* compatibility */
  AW = (NV + 63) / 64; adj = calloc((size_t)NV * AW, sizeof(u64)); if (!adj) die("memory");
  long long ne = 0;
  for (int u = 0; u < NV; u++) for (int v = u + 1; v < NV; v++) {
    int p = vp[u], q = vp[v];
    if (p == q || inRad[p ^ q]) continue;
    int ok = 1;
    if (!weaken) for (int i = 0; i < 5 && ok; i++) for (int j = 0; j < 5 && ok; j++) if (vb[u][i] != vb[v][j] && __builtin_popcountll(pmask[vb[u][i]] & pmask[vb[v][j]]) >= 3) ok = 0;
    for (int k = 0; k < 2 && ok; k++) {
      int a = k ? v : u, b = k ? u : v;             /* every plane of b through vp[a] lies in a */
      for (int j = 0; j < 5 && ok; j++) if (pmask[vb[b][j]] >> vp[a] & 1) { int in = 0; for (int i = 0; i < 5; i++) in |= vb[a][i] == vb[b][j]; if (!in) ok = 0; }
    }
    if (ok) { adj[(size_t)u * AW + (v >> 6)] |= 1ULL << (v & 63); adj[(size_t)v * AW + (u >> 6)] |= 1ULL << (u & 63); ne++; }
  }
  printf("graph: %d vertices, %lld edges\n", NV, ne);
  if (ctrl) { int rc = control(ctrl); free(adj); free(seen); return rc; }

  /* the group G preserving B: closure of transvections (and, for rank 4, maps adding radical vectors) */
  int gen[80][6], ng = 0;
  for (int v = 1; v < 64; v++) if (!inRad[v]) { for (int i = 0; i < 6; i++) gen[ng][i] = (1 << i) ^ (B(1 << i, v) ? v : 0); ng++; }
  if (rk == 4) for (int i = 0; i < 6; i++) for (int j = 4; j < 6; j++) if (i != j) { for (int k = 0; k < 6; k++) gen[ng][k] = 1 << k; gen[ng][i] ^= 1 << j; ng++; }
  for (int g = 0; g < ng; g++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if (B(gen[g][i], gen[g][j]) != B(1 << i, 1 << j)) die("generator does not preserve the form");
  size_t HS = 1u << 23, ngrp = 0; u64 *hs = calloc(HS, sizeof(u64)), *grp = malloc(sizeof(u64) * 1600000); if (!hs || !grp) die("memory");
  #define KEY(g) ((u64)(g)[0] | (u64)(g)[1] << 6 | (u64)(g)[2] << 12 | (u64)(g)[3] << 18 | (u64)(g)[4] << 24 | (u64)(g)[5] << 30)
  #define INSERT(k) do { size_t h_ = ((k) * 0x9E3779B97F4A7C15ULL) >> 40; int new_ = 1; while (hs[h_ & (HS - 1)]) { if (hs[h_ & (HS - 1)] == (k) + 1) { new_ = 0; break; } h_++; } \
                         if (new_) { if (ngrp == 1600000) die("group too large"); hs[h_ & (HS - 1)] = (k) + 1; grp[ngrp++] = (k); } } while (0)
  { int id[6]; for (int i = 0; i < 6; i++) id[i] = 1 << i; u64 k = KEY(id); INSERT(k); }
  for (size_t gi = 0; gi < ngrp; gi++) { int g[6], c[6]; for (int i = 0; i < 6; i++) g[i] = grp[gi] >> (6 * i) & 63;
    for (int h = 0; h < ng; h++) { for (int i = 0; i < 6; i++) c[i] = app(gen[h], g[i]); u64 k = KEY(c); INSERT(k); } }
  free(hs);
  printf("group: order %zu\n", ngrp);
  if (ngrp != (rk == 6 ? 1451520u : 1105920u)) die("unexpected group order");

  /* vertex orbits under G */
  static int orb[MAXV], orbRep[MAXV], orbSize[MAXV]; int norb = 0;
  for (int v = 0; v < NV; v++) uf[v] = v;
  for (int h = 0; h < ng; h++) for (int v = 0; v < NV; v++) { int w = vimage(gen[h], v); if (w < 0) die("vertex image"); int a = ufind(v), b = ufind(w); if (a != b) uf[a] = b; }
  { static int idx[MAXV]; for (int v = 0; v < NV; v++) idx[v] = -1;
    for (int v = 0; v < NV; v++) { int r = ufind(v); if (idx[r] < 0) { idx[r] = norb; orbRep[norb] = v; orbSize[norb] = 0; norb++; } orb[v] = idx[r]; orbSize[orb[v]]++; } }
  printf("vertex orbits under G: %d (sizes", norb); for (int t = 0; t < norb; t++) printf(" %d", orbSize[t]); printf(")\n");

  /* tasks: (orbit t, its representative r, a representative w of an orbit of Stab(r)) */
  int *sorb = malloc(sizeof(int) * (size_t)norb * NV), ntask = 0, (*task)[2] = malloc(sizeof(int[2]) * (size_t)norb * NV);
  int (*stab)[6] = malloc(sizeof(int[6]) * 20000); if (!sorb || !task || !stab) die("memory");
  for (int t = 0; t < norb; t++) {
    int r = orbRep[t], nst = 0;
    for (size_t gi = 0; gi < ngrp; gi++) { int g[6]; for (int i = 0; i < 6; i++) g[i] = grp[gi] >> (6 * i) & 63;
      if (app(g, vp[r]) == vp[r] && vimage(g, r) == r) { if (nst == 20000) die("stabilizer too large"); memcpy(stab[nst++], g, sizeof g); } }
    if ((size_t)nst * orbSize[t] != ngrp) die("orbit-stabilizer check failed");
    for (int v = 0; v < NV; v++) uf[v] = v;
    for (int s = 0; s < nst; s++) for (int v = 0; v < NV; v++) { int a = ufind(v), b = ufind(vimage(stab[s], v)); if (a != b) uf[a] = b; }
    static int idx[MAXV]; int ns = 0, nt0 = ntask; for (int v = 0; v < NV; v++) idx[v] = -1;
    for (int v = 0; v < NV; v++) { int rr = ufind(v); int fresh = idx[rr] < 0; if (fresh) idx[rr] = ns++; sorb[(size_t)t * NV + v] = idx[rr];
      if (fresh && v != r && orb[v] >= t && isadj(r, v)) { task[ntask][0] = t; task[ntask][1] = v; ntask++; } }
    printf("orbit %d: stabilizer order %d, %d stabilizer orbits, %d second vertices\n", t, nst, ns, ntask - nt0);
  }
  free(grp); free(stab);

  /* search */
  u64 *stack = calloc((size_t)AW * 16, sizeof(u64)); if (!stack) die("memory");
  for (int k = 0; k < ntask; k++) {
    int t = task[k][0], w = task[k][1], r = orbRep[t];
    memset(bref, 0, sizeof bref); memset(ccnt, 0, sizeof ccnt); ncl = 0;
    int ok = pushV(r); cl[ncl++] = r; ok &= pushV(w); cl[ncl++] = w;
    if (ok) {
      for (int i = 0; i < AW; i++) stack[i] = 0;
      for (int v = 0; v < NV; v++) if (v != r && v != w && orb[v] >= t && sorb[(size_t)t * NV + v] >= sorb[(size_t)t * NV + w] && isadj(r, v) && isadj(w, v)) stack[v >> 6] |= 1ULL << (v & 63);
      dfs(stack);
    }
  }
  long long viol = 0;
  printf("size  cliques  spanning  no-functional  with-completion  completions\n");
  for (int m = 10; m <= 12; m++) {
    printf("%4d %8lld %9lld %14lld %16lld %12lld\n", m, nClique[m], nSpan[m], m <= 11 ? nFuncFail[m] : 0, nCompleted[m], nComp[m]);
    viol += nViol[m];
  }
  printf("completions: %lld, distinct sections (as sets of planes): %zu, aborted branches: %lld\n", completions, nseen, aborted);
  if (completions) { printf("focal points of completed sections:"); for (int i = 0; i < 64; i++) if (focalHist[i]) printf(" %d focal points: %lld", i, focalHist[i]); printf("\n");
    for (int i = 0; i < nw; i++) printf("functional weights on the focal points (weight:count): %s  [%lld completions]\n", wdist[i], wcount[i]); }
  free(stack); free(sorb); free(task); free(adj); free(seen);
  if (aborted) { printf("NOT DECIDED for rank %d: node limit reached\n", rk); return 1; }
  const char *what = (claimSize != 11 || claimOnes != 2) ? "the tested claim" : "SB2";
  printf(viol ? "%s FAILS for rank %d\n" : "%s HOLDS for rank %d\n", what, rk);
  return viol ? 1 : 0;
}
