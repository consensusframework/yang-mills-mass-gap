# RELATÓRIO 68-L — CONSTRUÇÃO LOCAL · Pedra 68 · A memória do espelho

**Construtor:** Claude Code (instância construtora) · **Base:** S67 = `cd862831c98d5bbab8413d2bd6f0c389a2825700` (Versão 67) · **Candidato:** commit local `29824ba7a89556405d2552a4c08366db3eb4be35` na branch `stone68` (pai único S67), árvore `18428b9627408ed9048bf53cd84ef4b85154b627` · **Data:** 2026-12-22 · **HARD STOP** antes de QA1 e Kimi; sem push.

## Para a Ju, em palavras simples

A Pedra 68 saiu do ensaio e virou oito módulos do projeto, exatamente com os mesmos enunciados e provas que fecharam na fita A. Primeiro conferi o que a coordenação pediu no adendo (o deslocamento de uma linha entre B3 e B4, o censo, a bancada, os testes e as hipóteses). Depois promovi os arquivos, compilei de novo do zero numa cópia limpa da Versão 67, rodei os dois controles e as dez pontes da coordenação, e congelei um único commit local. Tudo verde: 160 módulos construídos do zero, 0 erros, nenhum aviso novo, 1.784 certidões (1.509 antigas idênticas + 275 novas), 0 `sorryAx`, e os conferidores da coordenação passaram em todas as etapas.

## 0. Conferências prévias
- Transporte 6/6; original da A idêntico; `conferir68.py base` e `a ZIP_A` PASS (ver `00_custodia/conferir68_base_a.log`).
- Remoto em leitura: `main` e `zenodo-v67` em S67; S67 = merge do #71 com pais `aceb207e…`, `b6ec869b…`; run 571 success; Release publicada com os quatro digests da fita A (notas 39.428 B); 0 PRs; 0 `stone68*`.
- Clone isolado e limpo em S67: árvores `ca06d776…`/`60b0748f…`/`d59c9c9e…`; 400 arquivos e modos iguais ao snapshot; censo 152 / 52.821 / 3.025 / 1.509; toolchain v4.15.0; manifesto `c376bbe9…`; nove pins iguais aos HEADs da cache de dependências (lista em `clone_bench_setup.txt`).

## 1. 68-A-C1
`ADENDO_68-A-C1.md`: cinco grupos respondidos com evidência; nenhuma falha de mérito ou identidade; registros complementares da A anexados à parte com procedência (`clean_run1`, HEADs da cache, 400 arquivos da bancada).

## 2. Promoção
| W68_… | Módulo | Nomes | Linhas | Mudanças fora do cabeçalho |
|---|---|---:|---:|---|
| Reflect | WilsonReflectionGeometry | 75 | 480 | nenhuma |
| Transport | WilsonReflectionTransport | 18 | 196 | import |
| Photo | WilsonReflectionPhotograph | 43 | 359 | import |
| Seam | WilsonReflectionSeam | 24 | 308 | import |
| Gain | WilsonReflectionGain | 20 | 304 | import |
| Zero | WilsonReflectionZero | 11 | 207 | import |
| Signs | WilsonSignPhotograph | 69 | 387 | import; `instance` → `scoped instance` em `Foto.instIsInvInvariantSignLaw` |
| Unitary | WilsonUnitaryReflection | 15 | 143 | import; `scoped instance` em `instPolishSpaceMatrix` e `instPolishSpaceUG`; quatro `example` removidos e docstring da seção reescrita |

Nove caminhos, modo 100644: os oito módulos e `Phase3/lakefile.toml` (oito globs ao fim da lista). Corpos byte-idênticos às fontes congeladas da A fora do cabeçalho, dos imports, dos três prefixos e dos `example` (diffs em `09_diffs_promocao/`). Cabeçalhos em inglês no padrão da 67 (pergunta, enunciado, o que se afirma e não se afirma, créditos: arquitetura GPT Astra / Can, construção Claude Code (instância construtora), coordenação humana Jucelha Carvalho, base S67, adaptações dos protótipos C1–C4 atribuídas); a linha herdada "instance of the base …" foi retirada e a prosa reescrita. Um `#print axioms` por nome, com nome completo, após o fechamento dos namespaces: 275 comandos. Regex do README: 272 nas oito (as três `scoped instance` não contam). Nenhuma linha de comentário começa por palavra de declaração ou comando.

## 3. Controles privados
- **Build dirigido** dos oito no clone (`03_build_dirigido/`): rc=0, 129 módulos construídos (121 dependências do projeto + os 8 novos), 0 Replayed do projeto, 0 erros, **0 avisos nos oito**, 275 certidões novas com listas de axiomas iguais nome a nome às da A limpa (`MATRIZ_A_L.tsv`, coluna `axioms_L_rebuild`).
- **Controles gerados** por `conferir68.py gerar` (diffs conferidos: só o import de produção e `open scoped …Foto` nos testes; só os imports na sonda): `T68L_Tests.lean` rc=0, 0 avisos; `T68L_Sonda.lean` sobre o olean privado dos testes rc=0, 0 avisos; `conferir68.py sonda`: **PASS, 351 nomes, tipos impressos e listas iguais** ao integrador limpo da A.
- **Pontes** `T68L_Pontes.lean` compiladas sem modificação contra a produção (sem depender dos testes): rc=0, 0 avisos; `conferir68.py pontes`: PASS, P1–P10 no trio. Conferência à mão dos enunciados: P1 costura com raios `r ≠ k` independentes (sem simetrias); P2/P3/P4 E2 nos casos suporte vazio, `C = 0` e `β = 1/40000` (igualdade, igualdade e cota `(2C|s|(27/5000)^r)²`); P5 `(B(f,g) − B(hᵣf,g))² ≤ ε²·B(g,g)`; P6 nulidade estável por fator do plano; P7 `B(F²,F²) = 8` (distinto do controle centrado 4); P8 `|F| = 1 + X` e `|ΘF| = |F|` ponto a ponto; P9 ínfimos 2 e 0; P10 cota finita em U(n) na ponta do regime. Os quatro `example` de inferência compilaram à parte. As pontes não são resultados do candidato.

## 4. Rebuild integral e congelamento
- **Cópia nova limpa** de S67 por `git archive` (400 arquivos; árvore `ca06d776…` reconstituída como commit), **só o diff final** aplicado (`stone68_staged.diff`, SHA-256 `28b9c631…`, idêntico byte a byte ao `stone68_candidate.diff` extraído do commit), árvore resultante `18428b96…` = árvore do candidato; nenhum artefato do projeto; cache de dependências anexada com os nove HEADs iguais aos pins (`05_rebuild_integral/rebuild_env.txt`); manifesto `c376bbe9…` antes e depois; status limpo após o build (apenas as nove entradas aplicadas no índice).
- **`lake build` integral** (`rebuild_lake_build.log`, rc=0, 20:58:22Z–~21:17Z): **160 Built distintos / 0 Replayed do projeto**, 1.332 replays de dependências (Mathlib) discriminados, 0 erros, `Build completed successfully.`; **114 blocos de aviso herdados, multiconjunto igual** ao log `build_full_clean.log` da QA1-67 (referência extraída do ZIP v67, SHA `d48d3ae9…`), **nenhum aviso nos oito módulos novos**; **1.784 = 1.509 + 275** certidões: as 1.509 antigas com mesmo módulo, linha e conjunto de axiomas; as 275 novas nos oito módulos com **229 triplas, 29 pares {propext, Quot.sound}, 16 só {propext}, 1 vazia** (`S68.σ`); zero `sorryAx`. `conferir68.py limpo`: **PASS 160/0; 114 blocos; 1784 nomes**. Leitura própria independente (`read_rebuild.py`, saída em `LEITURA_REBUILD.txt`, mapa em `CERTIDOES_1784.tsv`): mesmas conclusões, sem comparar pela ordem global do Lake.
- **Censo** (`CENSO_L.txt`): 160 módulos; 55.205 LF (52.821 + 2.384); 3.297 linhas pela regex do README (3.025 + 272; as três `scoped instance` não entram); 1.784 comandos `#print axioms`; 160 globs iguais ao conjunto de módulos; 408 arquivos (400 + 8).
- **Matriz A→L** (`MATRIZ_A_L.tsv`, 275 linhas): nome, origem, linha B3 das tabelas da A, linha final da A (B4), módulo e linha de declaração na L, linha do `#print axioms` em coluna distinta, tipo completo impresso (integrador limpo da A), axiomas da A, alteração (272 "só cabeçalho/imports", 3 "instance → scoped instance"), axiomas do rebuild e estado: **275 PASS**.
- **Pré-commit**: tipos conferidos pela sonda (351/351); diff restrito a nove caminhos, modo 100644; `git diff --check` limpo; status limpo; 152 módulos anteriores com blobs idênticos a S67 (dos 400 arquivos só `lakefile.toml` muda, uma linha); `HasLatticeMassGap`, pins, workflow, documentação e módulos anteriores intocados.
- **Commit único** `29824ba7a89556405d2552a4c08366db3eb4be35`, pai único S67, árvore `18428b96…` (Phase3 `3ef3fdd8…`, LatticeGauge `714341d7…`), autor/committer `Claude <noreply@anthropic.com>`, trailers usuais, assinatura SSH presente (`%G?` = N), **não autenticada**. Diff completo `git diff --binary --full-index --no-ext-diff --no-textconv S67 C` → `stone68_candidate.diff` (146.337 B). Bundle incremental `S67..stone68` → `stone68_candidate.bundle` (36.309 B), `git bundle verify` OK, reconstruído em outro clone limpo: mesmo SHA, mesma árvore, mesmos pais, 408 arquivos, status 0, diff e árvores (modos, blobs, caminhos) byte-idênticos (`06_candidato/reconstruction.txt`). Refs remotas relidas ao fim: inalteradas (`remote_end.txt`).

## 5. Limites
- Os testes (76 nomes), o integrador e as pontes ficam fora da árvore; só os 275 nomes do núcleo são promovidos.
- Não se promoveram as extensões opcionais não executadas em Lean (controle ℤ/3; espelho com interação).
- As três simetrias permanecem hipóteses explícitas; `Regime` não as fornece. Em U(n), a lei `μU` é a instância escolhida, não hipótese do teorema geral.
- Assinatura SSH presente no commit, não autenticada. Nenhuma escrita remota; HARD STOP antes de QA1 e Kimi.
