# At most fifteen α-points in a binary q-Fano plane: a Lean 4 reduction to two finite searches

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 2026-12-27

The existence of a binary q-analog of the Fano plane is open. We prove in Lean 4 (v4.37.1, without Mathlib and without axioms) that two statements about its hyperplane sections, SB1 and SB2, imply that such a plane has at most 15 α-points and at least 112 non-α-points; the published upper bounds are 42 (Kurz), 22 (Braun) and 21 (Badalov). SB1 is Badalov's theorem that a section has at most 15 focal points. SB2 says that a spanning set of at least 10 focal points has at most 11 elements and that some nonzero functional is 1 on at most two of them; we establish it by an exhaustive computer search, which is included in the package. Under SB1 alone at least 2032 of the 2667 five-subspaces are not β-flats. Without any hypothesis Lean proves parts of Kurz's Lemma 3.2, that four explicit sections have exactly 11, 15, 15 and 11 focal points, and that the blocks of a design inside a hyperplane form a section. The proofs of SB1 and SB2 are not formalized; every theorem that uses them names them.

## 이진 q-파노 평면과 α점 상한

q-파노 평면(2-(7,3,1)_q 부분공간 설계)의 존재는 Kurz(arXiv:2611.30333v1)의 표현으로 "모든 소수
거듭제곱 q 에서 열려 있는" 문제입니다. q = 2 일 때 Kurz 는 초평면 안의 블록 45개를 살펴 β-flat 과
초점을 정의하고, 한 단면에서 β-flat 이 최대 몇 개인지 물었습니다(문제 8.2). 알려진 α점 상한은
42(Kurz), 22(Braun), 21(Badalov)입니다. 이 꾸러미는 설계의 존재 여부를 정하지 않습니다.

## 가정 없이 증명한 것 (정의만 사용)

- 단면 네 개 `section6D`·`section5D`·`section4D`·`section6Db`: 초점이 정확히 11·15·15·11 개,
  β-flat 도 11·15·15·11 개. 초점이 생성하는 공간의 차원은 6·5·4·6.
- 두 생성 예(11점)에서 63개 비영 범함수의 값 1 개수 분포는 2:4개, 4:14개, 6:36개, 8:9개.
- 모든 추상 단면: 블록 45개, 5차원 부분공간마다 블록 5개, 초점과 β-flat 의 일대일 대응
  (Kurz 보조정리 3.2 의 일부).
- 설계를 초평면에 제한하면 추상 단면이 되고, α점은 그 단면의 초점이다(Kurz 보조정리 2.2(c)).

## 가정 아래 증명한 것

- `SB1`: 모든 추상 단면의 초점은 15개 이하. Badalov 가 컴퓨터 전수 탐색으로 증명한 결과(문제 8.2 의 답)입니다. 같은 최댓값은 GitHub elder-plinius/V3R1T4S 풀 리퀘스트 1169(2026-11-18)와 Z. He 의 Zenodo 기록(2026-12-01, 12-18 삭제)에도 적혔습니다. 이 꾸러미에서는 Badalov의 결과를 가정으로 둡니다.
- `SB2`: 생성하는 초점 10개 이상의 목록은 11개 이하이고, 그중 두 점 이하에서만 1 인 비영 범함수가
  있다. 생성 초점의 기존 상한은 극성이 있는 경우 19(Kurz), 일반적으로 17(Braun), 13(Badalov)입니다. 탐색 프로그램과 출력은 `search/` 에 있고, 형식화하지 않았습니다.
  계수 6에서는 생성 클릭 717,760개, 135,092개, 10,212개 중 완성이 없습니다. 계수 4에서는 크기 10, 11, 12의 생성 클릭이 각각 931개, 72개, 0개입니다. 완성 372건에서 서로 다른 블록 집합은 48개이며, 완성된 단면마다 초점이 정확히 11개입니다.
- `SB1`·`SB2` 아래: α점 15개 이하, 비α점 112개 이상.
- `SB1` 아래: 5차원 부분공간 2667개 중 β-flat 이 아닌 것이 2032개 이상.

가정을 쓰는 정리는 이름 끝(`…_of_SB1_SB2`, `…_of_SB1`)과 문장에 그 가정을 밝힙니다.

## 검증

- Lean 4.37.1, Mathlib 없음, 모듈 20 개, 선언 1,091 개 모두 공리 0
  (`#print axioms`, 직접 추적, `leanchecker`, `nanoda` 허용 공리 없음 2,013 선언).
- `check/integer_check.py`: 파이썬 정수 연산만으로 Lean 과 따로 다시 계산, 30,387 건 `BAD=0`.
- `verify.py`: 정상 실행은 `EXIT=0`, `--force-fail` 은 심어 둔 오류를 하나씩 모두 잡아 `EXIT=1`.

## 파일

`README.md`(영문 안내), `MANUSCRIPT.md`·`MANUSCRIPT.tex`·`MANUSCRIPT.pdf`(원고), `STATEMENTS.txt`(정리 문장),
`src/`(Lean 원본, 가정은 `src/FanoSections/Design/Hypotheses.lean`), `check/`(정수 검산),
`search/`(SB2 탐색과 기록), `data/sections.json`(단면 자료), `verify.py`, `SHA256SUMS.txt`.

## AI 사용 공개

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
