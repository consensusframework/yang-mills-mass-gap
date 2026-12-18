# RELATÓRIO 65-L — construção local do candidato da Pedra 65

Instância construtora (Claude Fable 5.1, ambiente Claude Code). Data: 2026-12-17 (UTC). Fita: `00_FITA_65-L.md` (com `01_LEITURA_DA_COORDENACAO.md`) do transporte `PEDRA65_PARA_FABLE_65-L.zip` (4.394.412 bytes, SHA-256 `0711fd7ddf645cdf50d982822b89c50adc45d9ca8e5f66976450f79efa192fe5`). Limite respeitado: um único commit local em `stone65`; sem push, PR, CI remoto, tag, Release, DOI, Zenodo, workflow, documentos da árvore, QA1, Kimi ou Pedra 66. HARD STOP no candidato local.

## 0. Custódia e bancada

- Transporte em pasta vazia: CRC íntegro, nomes seguros, sem duplicatas, manifesto raiz 10/10 com cobertura exata (só o próprio manifesto fora). Os três originais em `originais/` são byte-idênticos aos arquivos que recebi e entreguei (transporte 65-A, relatório A, evidências A); `python3 -I -B controle/conferir65.py a`: **PASS** (94/94; 1906 LF; 164 + 73 + 11; sonda 248/248; QA1-64 135/0, 853, 114 blocos). Os ZIPs foram descompactados em pastas separadas; as fitas internas foram tratadas como históricas.
- Base X = `465911cca8bee600cb3a301a08a70068d2f22e0a` conferida pelo Git na cópia isolada (clone local novo): pais `6d8d3e74…` e `e492a2d2…`; árvores raiz `f2ff6e0d…`, `Phase3` `84e0553c…`, `LatticeGauge` `760b926a…`; 331 arquivos, 135 módulos; status limpo; nenhuma branch `stone65` local ou remota. Remoto (só leitura): `main` = X, tag `zenodo-v64` → X, Release publicada (2026-12-17T11:48:24Z), 0 PRs abertos, run 546 `success` em X. Nenhuma ref movida.
- Lean 4.15.0, Lake 5.0.0; `lake-manifest.json` `c376bbe9…1227` e toolchain conferidos antes e depois; 9/9 pins no checkout. Sem `lake update`. Cache declarado: `.lake/build` da bancada da 65-A (que era X com três módulos recompilados) para o build dirigido; pacotes pinados por symlink para o cache compartilhado das bancadas anteriores (`stone63/a/v62/Phase3/.lake/packages`, revisões conferidas).

## 1. 65-A-C1

Cinco itens conferidos sobre o material original e os tipos impressos; todos se confirmam; nenhum toca provas, tipos ou custódia. `ADENDO_65-A-C1.md` entregue à parte. Resumo: 1.906 LF (não 1.905), 164 núcleo (135 teoremas) + 73 testes (53 teoremas) + 11 gerados (2 construtores, 9 projeções); `muInf` sem `StandardBorelSpace` no tipo e 19 nomes com ela; alcances de T2/T8/T9; 8 tentativas com `rc=1`, a quinta de Windows por erro de comando; extrator de cabeçalhos cortando em `(α`, inventário auxiliar com caminhos realocados.

## 2. Construção

| Fonte A | Módulo L | Linhas | Declarações | `#print axioms` |
|---|---|---:|---:|---:|
| S65_Windows | `LocalWindowMarginals` | 393 | 50 | 50 |
| S65_Extension | `LocalMeasureExtension` | 303 | 36 | 36 |
| S65_Cover | `LocalCoverCompactness` | 247 | 20 | 20 |
| S65_Limit | `LocalInfiniteMeasure` | 290 | 27 | 27 |
| S65_Integral | `LocalIntegralRepresentation` | 367 | 31 | 31 |

- Corpos byte-idênticos aos fontes finais de A (verificado por script, retirados cabeçalho, imports e as linhas `#print axioms`): nomes públicos, universos, instâncias e hipóteses inalterados; `Regime`, `Code` e `muInf` mantidos. Cabeçalhos em inglês no padrão da 64 (pergunta, enunciado, o que se afirma e não, higiene), sem marcas de ensaio. Imports: o primeiro mantém `LatticeGauge.LocalEventProbability` e `LatticeGauge.LocalSquareCorrelation`; cada um dos demais importa o predecessor. 164 `#print axioms` na coluna zero ao fim de cada módulo, nomes completos, inclusive as duas `structure`s, as quatro `abbrev`s e as três `instance`s. Nenhuma instância ou exemplo dos sinais; sonda e `maxRecDepth` fora do projeto.
- `Phase3/lakefile.toml`: cinco globs acrescentados ao fim da única linha de globs, ordem anterior preservada (140 globs). Nenhum dos 135 módulos anteriores, `.github`, toolchain, manifesto ou documento tocado. Modos 100644.
- Build dirigido dos cinco módulos (`lake build` dos cinco alvos, 297 s): rc=0, 5 `Built`, 0 erros, **0 avisos nos cinco módulos**, 164 certidões dos cinco módulos, 0 `sorryAx`.

## 3. Controles externos

Diretório `ctl/` fora da árvore, `.olean` próprios, `lake env` do projeto com só `ctl/priv` acrescentado ao `LEAN_PATH` (nenhum `S65_*.olean` de A no caminho, verificado). Ordem: `T65L_Tests`, `T65L_TestsSign`, `T65L_Sonda`, `T65L_Pontes`; os três primeiros conferidos por `diff` como cópias dos finais de A com um `import` adaptado. Todos rc=0, 0 erros, 0 avisos; nenhum reparo foi necessário.

- Sonda: 248 `#check @` e 248 `#print axioms`; `conferir65.py sonda` sobre o log bruto: **PASS** (248 nomes, tipos impressos e listas iguais aos de A). Matriz A→L própria: 248/248 tipos idênticos, 248/248 listas idênticas, nenhum nome extra (`MATRIZ_A_L.md`).
- Pontes P1–P6 (propostas da coordenação, executadas pelo construtor sem reparo): seis certificados impressos, todos com a tripla. P1 `by_code` (via `Code`, sem instância boreliana, massa 1 e invariância de `lam`); P2 `whole_sequence` (toda a `Aseq` converge para `∫ f ∂muInf`, sem caixa no enunciado); P3 `finite_error` (cota `K64 C |s| · E R` da 64 para o erro de integração sob qualquer solução); P4 `windows` (inclusão estrita e incomparabilidade concretas com as igualdades de massas); P5 `escaping` (mesma família: sem janela comum e limite zero, `h` sobrejetiva e mensurável); P6 `first_minus` (duas soluções coincidem na união não local de T7, igual à soma). P4–P6 são testes, não resultados para a árvore.
- `MATRIZ_TESTES.md`: classificação de T1–T10 e P1–P6 (identidade de tipos / aplicação / nova demonstração / inspeção), autoria (propostas da coordenação, execução do construtor), nenhum cenário do roteiro sem controle.

## 4. Rebuild limpo integral e controles finais

Cópia nova sem artefatos do projeto (336 arquivos = 331 de X + 5 módulos; byte-idênticos à árvore de trabalho), pacotes pinados por symlink, `lake build` integral: rc=0, 715 s; **140 `Built` distintos / 0 `Replayed`**, 0 erros, `Build completed successfully.`; 114 blocos de aviso herdados (0 nos cinco novos; os demais `warning:` do log são das dependências replayed, separados); **1.017 saídas de axiomas = 853 + 164**, 1.017 nomes únicos, 0 `sorryAx`, todas as listas subconjuntos da tripla; log bruto `build_full_clean.raw.log` 2.645.802 bytes, SHA-256 `c70949bc04bb78b8c91c751f16e1847fbda10302f349af295d3399ef9eceb3d4`.

- `conferir65.py limpo LOG`: **PASS 140/0; 114 blocos; 1017 nomes = 853 anteriores + 164 do núcleo**.
- Leitura própria contra a referência QA1-64 de dentro do snapshot de X (`QA1_64_evidence.zip` `c7f9f994…`, `build_full_clean.log` `7b9c4417…`): 140 = 135 + 5 `Built`, 0 `Replayed`; 114 blocos de aviso em multiconjunto idêntico, 0 nos novos; os 853 nomes herdados com (módulo, linha, axiomas) idênticos e a ordem dentro de cada um dos 54 módulos preservada (a intercalação global entre módulos difere, pois o Lake imprime os módulos conforme terminam); 164 novos no módulo certo (50/36/20/27/31) com histograma 142 triplas, 20 `{propext, Quot.sound}`, 2 vazias (`fib`, `Bits`); nenhum duplicado; nenhum `sorryAx`.
- Censo pelo método do README na cópia limpa: **140 módulos, 47.296 linhas LF, 2.534 linhas de declaração (2.370 + 164), 1.017 comandos `#print axioms` (853 + 164)**; os cinco novos: 1.600 linhas, 164 declarações.
- Higiene nos cinco módulos: 0 `sorry`/`admit`/`native_decide`/axioma/`set_option`/`unsafe`/`implemented_by`; lints resolvidos por `omit … in` com escopo exato; CI, manifesto e pins intactos.

## 5. Commit local

- **C = `7beefe015f4cec81b0cb653385d5e12acacb77be`**, pai único X, branch `stone65`; autor e committer `Claude <noreply@anthropic.com>`, trailers habituais, cabeçalho `gpgsig` SSH presente — **não autenticado** (sem arquivo de signatários; a presença não é autenticação).
- Árvores: raiz `10d830782e017bdac19bc8fb39dc377085100868`, `Phase3` `816b73db496f0b6cb0dd34f68d603320537074ef`, `Phase3/LatticeGauge` `9fe448878a2bfb953722efade3caadd627569075`. Diff X→C: 6 caminhos (5 novos 100644 + `Phase3/lakefile.toml`), +1.601/−1 (1.600 linhas dos módulos + a linha de globs).
- `stone65_candidate.bundle` (`git bundle create … X..stone65`), verificado (`git bundle verify`) e reconstruído em segunda cópia limpa a partir de X: mesmo SHA, mesmos pais e árvores, fontes e diff byte a byte iguais. `stone65_candidate.diff` = `git diff --no-color --no-ext-diff --no-textconv --binary 465911cca8bee600cb3a301a08a70068d2f22e0a C`.
- Estado final: `stone65` = C; `main` local = X; remoto intocado (reconferido após o commit); nenhum hook de publicação.

## 6. Registros

- Um `lake build` integral foi iniciado por engano no diretório de trabalho (erro de `cd` no script de cópia) e interrompido em segundos; não alterou nenhum arquivo versionado (status conferido) e seu log foi descartado; o rebuild limpo válido é o da cópia nova.
- A sonda e os controles de A elaboraram em L sem reparo; as pontes P1–P6 também.
- Sem consulta ao Zenodo; nenhuma outra base; tudo no pin da Mathlib.

## 7. Entregáveis

`ADENDO_65-A-C1.md`, `RELATORIO_65-L.md` (este, fora do ZIP), `STONE65L_evidence.zip`, `stone65_candidate.bundle`, `stone65_candidate.diff`; hashes na mensagem de entrega. O candidato não está auditado: HARD STOP antes da QA1.
