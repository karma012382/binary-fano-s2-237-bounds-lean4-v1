# search/ — the exhaustive search behind SB2

`sb2_search.c` decides the hypothesis `SB2` of the manuscript (Section 5) by an exhaustive search.
It is one C99 file with no input files and no dependencies beyond a C compiler with the GCC/Clang
builtins (`__builtin_popcountll`, `__builtin_ctzll`, `__builtin_parity`). The head comment of the
file states SB2, the reduction to two fixed alternating forms and the search.

## Build and run

    gcc -O2 -o sb2_search sb2_search.c
    ./sb2_search 6        # rank-6 form;  ends with "SB2 HOLDS for rank 6", exit code 0
    ./sb2_search 4        # rank-4 form;  ends with "SB2 HOLDS for rank 4", exit code 0

The two runs are independent and can run at the same time. On a desktop PC (Windows 11, GCC 16.2,
`-O2`) both together took 47 seconds of wall time; the rank-6 run alone takes about a minute, the
rank-4 run about 15 seconds. Memory stays below 100 MB.

## Expected output

    form: rank 6, radical points 0
    graph: 3528 vertices, 1874880 edges
    group: order 1451520
    vertex orbits under G: 3 (sizes 1260 1890 378)
    ...
    size  cliques  spanning  no-functional  with-completion  completions
      10  1008959    717760           4150                0            0
      11   190628    135092           5584                0            0
      12    15121     10212              0                0            0
    completions: 0, distinct sections (as sets of planes): 0, aborted branches: 0
    SB2 HOLDS for rank 6

    form: rank 4, radical points 3
    graph: 3360 vertices, 1751040 edges
    group: order 1105920
    vertex orbits under G: 2 (sizes 480 2880)
    ...
    size  cliques  spanning  no-functional  with-completion  completions
      10      931       931              0              320          336
      11       72        72              0               36           36
      12        0         0              0                0            0
    completions: 372, distinct sections (as sets of planes): 48, aborted branches: 0
    focal points of completed sections: 11 focal points: 372
    functional weights on the focal points (weight:count): 2:4 4:14 6:36 8:9  [372 completions]
    SB2 HOLDS for rank 4

Columns: `cliques` are pairwise compatible lists of vertices found from the orbit representatives,
`spanning` those whose points span `F₂⁶`, `no-functional` those with no nonzero functional that is
1 on at most two of the points (sizes 10 and 11 only), `with-completion` those that extend to at
least one section, and `completions` the number of extensions. One section can arise from several
cliques, so the 372 completions give 48 distinct sets of planes. SB2 fails exactly when a spanning
clique of size 12, or a spanning clique of size 10 or 11 in the `no-functional` column, has a
completion; the program reports `SB2 FAILS` and exits with code 1 in that case. The full output of
both runs is in `sb2_search.log`.

## Controls

    ./sb2_search 4 --control control_section6D.txt     # CONTROL OK
    ./sb2_search 4 --control control_section6Db.txt    # CONTROL OK
    ./sb2_search 4 --claim-size 10                     # the tested claim FAILS for rank 4 (exit 1)
    ./sb2_search 4 --claim-ones 1                      # the tested claim FAILS for rank 4 (exit 1)
    ./sb2_search 4 --weaken                            # 3148800 edges, 336888 cliques of size 10

- `--control FILE` reads a section (45 lines of 7 points), here `section6D` and `section6Db` of
  `data/sections.json`. The program finds its 11 focal points as vertices, checks that they are
  pairwise compatible, runs the completion search from them and requires the section itself among
  the completions.
- `--claim-size 10` and `--claim-ones 1` test two stronger statements than SB2 ("at most 10
  entries", "a functional that is 1 on at most one entry"). Both are false, and the program must say
  so: the 11-point cliques complete, and 377 of the 931 10-point and all 72 11-point cliques have no
  such functional.
- `--weaken` drops the no-shared-line condition from compatibility. The graph and the clique counts
  change (1,751,040 → 3,148,800 edges, 931 → 336,888 cliques of size 10), while the completion step,
  which checks lines again, still finds the same 372 completions.

The program was also built with `gcc -fsanitize=address,undefined` (GCC 13.3, Linux) and run on
both forms and on the control without a report.
