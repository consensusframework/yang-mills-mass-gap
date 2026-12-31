# ERRATA 70-L-C1 — precisão dos relatos da entrega 70-L

**Natureza:** errata exclusivamente documental ao `RELATORIO_70-L.md` (11.898 B, SHA-256 `dd57fa052ef4a3b81a786037a631f07de68f0027a490768b814cb9885b2b2181`) e ao `ADENDO_70-A-C1.md` (8.301 B, `3ffd5ad56f68ba05d325ef213cc077408aba2e53e0f4753fe21a3d36a0407dcd`). Os originais **não foram reescritos**; esta errata os acompanha. Sem Git, rede ou nova compilação: tudo resolvido sobre os registros já entregues em `STONE70L_evidence.zip`. Instância construtora: Claude Code. Coordenação científica: GPT Astra / Can. Coordenação humana: Jucelha Carvalho. Data: 30/12/2026.

## 0. Custódia

| Item | Resultado |
|---|---|
| Transporte `Fita70LC1.zip` | SHA-256 `aa42b105fa3ee21f5ba409ad4e74e22cbfd4f1585bf71bc4aa3f5995f6aaddc5` = mensagem de entrega; 7 arquivos, `SHA256SUMS.txt` 7/7 sem autoinclusão, CRC OK |
| `ORIGINAIS/` (5 avulsos) | byte-idênticos aos meus congelados da entrega L |
| `Fita70L.zip` | idêntico ao transporte de construção recebido; manifesto 19/19; `70L.patch` = `stone70_candidate.diff` |
| `STONE70L_evidence.zip` | manifesto 53/53; cópias internas do relatório, do diff e do bundle idênticas aos avulsos |

**Veredito:** nenhum defeito de identidade ou mérito. Os quatro itens são imprecisões de relato. **A conclusão sobre C não muda**: C = `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9`, pai único S69, árvore `2606bb3a0fec541cd77f3197f5800e15778f9ad1`, diff igual ao patch, código declarativo idêntico ao da A, 2.005 inspeções sem `sorryAx`.

## S-1 — De/para de comentários A → L (relatório §3 item 2, l.36; adendo §4, l.44)

**Conferido** (comparação linha a linha dos três módulos de C com os fontes da A, excluídos o docstring de cabeçalho, as linhas `import` e os `#print axioms` anexados; linhas de código iguais 286/142/85, isto é, **nenhuma prova, tipo, hipótese, ordem, instância ou nome mudou**, em acordo com a matriz de/para 182/182 corpos iguais). As diferenças de comentário são exatamente cinco:

| # | Local em C | Espécie | A (antes) | L (depois) |
|---|---|---|---|---|
| 1 | `WilsonReflectedHilbert.lean`, seção A2 | **título de seção** (`/-! ## … -/`), não docstring | "the completion `H` and the isometric embedding `ι`" | "the completion `H` and the reflected distance formula for `ι`" |
| 2 | `PH_mem_range` | docstring de teorema | "The range of the projection is the line of real multiples of `ω`." | "Every output is a multiple of `ω`. The converse follows from `PH_smul_ω`." |
| 3 | `sub_eq_zero_of_diag` (`WilsonReflectedPlane.lean`) | docstring de teorema | "The symmetric difference `T − PH` vanishes once its diagonal vanishes on a dense set." | "A symmetric continuous linear map vanishes if its diagonal vanishes on a dense set." |
| 4 | `norm_pow_T_sub_le_of_PH_eq` | docstring de teorema | "Equal means and a nonzero difference after one step: no later fusion, but geometric decay." | "Equal projections imply geometric decay of the distance, even if it is already zero." |
| 5 | `CovPos` (`WilsonSignCovarianceBridge.lean:113`, de `W70_Frontier.lean:110`) | docstring de **definição** | "**The open gap of G** (not proved in Stone 70): a positive covariance at some admissible `β > 0`." | "Strict positivity of the covariance for the specified measure; no existence is asserted." |

Mais os três cabeçalhos de módulo reescritos, os imports e os 112 `#print axioms` anexados. Nenhum outro comentário mudou.

**Erro no relatório l.36:** "três docstrings (`A2`, `PH_mem_range`, `sub_eq_zero_of_diag`, `norm_pow_T_sub_le_of_PH_eq`)" lista quatro itens, um dos quais (A2) é título de seção, e omite a docstring da definição `CovPos`. **Erro no adendo l.44:** "três docstrings de teoremas" omite `CovPos` (definição) e o título A2.

**Redação substitutiva (relatório §3, item 2, l.36):** "Diferença dos módulos para os fontes da A: os três cabeçalhos de módulo, um título de seção (A2), **quatro docstrings** — três de teoremas (`PH_mem_range`, `sub_eq_zero_of_diag`, `norm_pow_T_sub_le_of_PH_eq`) e uma de definição (`CovPos`) —, os imports e os `#print axioms`; **nenhuma linha de código** mudou (286 + 142 + 85 linhas iguais; matriz de/para 182/182 corpos iguais)."
**Redação substitutiva (adendo §4, l.44):** "… diferem dos meus fontes apenas em cabeçalhos de módulo, um título de seção, três docstrings de teoremas, uma docstring de definição (`CovPos`), imports e os `#print axioms` anexados."

**Impacto:** documental (inventário de comentários). Veredito sobre C: inalterado.

## S-2 — Contagens do rebuild limpo e do dirigido (relatório §1 l.17; §3 item 5, l.39)

**Recontado nos logs entregues** (`02_builds/limpo.log`, `02_builds/dirigido.log`), separando projeto e dependências:

| Medida | Rebuild integral (`limpo.log`) | Build dirigido (`dirigido.log`) |
|---|---|---|
| `Built` do projeto (`LatticeGauge.*`) | **169** | **3** (os três novos) |
| `Replayed` do projeto | 0 | **104** |
| `Built` de dependências | 0 | 0 |
| `Replayed` de dependências (todas `Mathlib.*`) | **1.332** | **1.332** |
| Passos Lake totais (`[k/n]`) | 6.007 | 5.975 |
| Cabeçalhos `warning:` no log, total | 4.713 | 4.701 |
| … em dependências (`.lake/…`) | 4.599 | 4.599 |
| … do projeto (`LatticeGauge/…`) | **114** (blocos herdados, multiconjunto = `avisos585.json`) | **102** (blocos antigos dos módulos reemitidos) |
| … nos três módulos novos | **0** | **0** |
| Inspeções `#print axioms` do projeto | **2.005** = 1.893 antigas + 112 novas | **1.568** = 1.456 antigas (dos 104 reemitidos) + 112 novas |
| … com lista vazia ("does not depend on any axioms") | **29** (todas antigas, presentes em `cert585.tsv`) | 29 |

Os 1.332 `Replayed` de dependências e os 4.599 cabeçalhos de aviso de dependências vêm da cache de pins reexecutada pelo Lake; não são do projeto e não foram contados nos 114/0.

**Erro no relatório ll.17 e 39:** "169 Built / 0 Replayed" sem dizer "do projeto" e sem registrar os 1.332 `Replayed` de dependências; o dirigido foi descrito como "3 Built / 1.436 Replayed" (l.15 da tabela) sem separar 104 do projeto e 1.332 de dependências, nem registrar 102 blocos antigos e 1.568 inspeções; as 29 listas vazias não foram explicitadas.

**Redação substitutiva (§1, l.17 e §3 item 5, l.39):** "rc 0, 1.419 s, **169 Built / 0 Replayed do projeto**, 0 Built / **1.332 Replayed de dependências (Mathlib, via cache de pins)**, 0 erros, `Build completed successfully`; 2.005 inspeções do projeto = 1.893 antigas (conjunto `(caminho, linha, nome, lista)` idêntico a `cert585.tsv`, **inclusive 29 com lista vazia**) + 112 novas (iguais às da A: 110 no trio, 2 em `{propext, Quot.sound}`); cabeçalhos de aviso: 4.713 no total, 4.599 de dependências, **114 blocos herdados do projeto** (multiconjunto = `avisos585.json`) e **0 nos três novos**."
**Redação substitutiva (§1, linha do build dirigido, e §3 item 3):** "254 s, rc 0, **3 Built / 104 Replayed do projeto**, 1.332 Replayed de dependências, 0 erros; **102 blocos de aviso antigos** reemitidos pelos módulos replayed, 0 nos três novos; **1.568 inspeções** do projeto = 1.456 antigas + 112 novas (29 com lista vazia); `conferir70.py direct` PASS; 112/112 certidões novas iguais às da A."

**Impacto:** documental (precisão de contagem); os totais do projeto já estavam certos. Veredito sobre C: inalterado.

## S-3 — Capturas do remoto (relatório §1, l.22)

**Conferido** (`00_custodia/remote_start.txt`, 1.192 B, 13:11:25Z; `00_custodia/remote_end.txt`, 875 B, 13:44:59Z). Os arquivos **não são idênticos**: horários distintos, a captura inicial lista os três últimos runs (585, 584, 583) e a final resume a um (585), com formato diferente nessa linha. **Campos comuns com valores iguais nas duas capturas:** `main` = `121378ea4a976be432efdc514d3e304ac1da7203`; tag `zenodo-v69` → o mesmo SHA; Release id 503124353, `draft=false`, `published_at` 2026-12-29T22:39:18Z, quatro ativos com os mesmos nomes, tamanhos e digests; ramos `stone70*` = 0; ramos no total = 131; PRs abertos = 0; run mais recente 585 em S69, `success`. Duas capturas pontuais **não** demonstram histórico completo nem imutabilidade do remoto entre 13:11 e 13:45; demonstram apenas que esses campos tinham os mesmos valores nos dois instantes. Nenhuma operação de escrita remota foi emitida por mim nesse intervalo, o que é afirmação sobre a minha conduta e não sobre o remoto.

**Erro no relatório l.22:** "Captura final (`00_custodia/remote_end.txt`) idêntica à inicial".

**Redação substitutiva (§1, l.22):** "Duas capturas só de leitura (13:11:25Z e 13:44:59Z; arquivos de 1.192 B e 875 B, com formatos e número de runs listados diferentes): **mesmos valores nos campos comuns** — `main` = `zenodo-v69` = S69, Release 503124353 publicada com os quatro digests = `BASE69`, 0 ramos `stone70*`, 131 ramos, 0 PRs, run 585 em S69 `success`. Não atesta imutabilidade entre as capturas; nenhuma escrita remota foi emitida por esta instância."

**Impacto:** documental (palavra "idêntica"). Veredito sobre C: inalterado.

## 4 — Delimitação da evidência do incidente do índice (relatório §6) e separação de enunciados

**Árvores e diffs, comparáveis diretamente antes/depois** (`01_candidato/apply_index.log`, 13:13:14Z; `00_custodia/incident_stash.log`, 13:25:27Z): `write-tree` = `2606bb3a…` nos dois registros; os quatro caminhos iguais aos bytes de `proposta/` no índice e na árvore de trabalho nos dois; `git diff --cached --full-index --binary S69` idêntico ao `70L.patch` nos dois; `conferir70.py index` PASS nos dois (`01_candidato/conferir70_index.log`, duas execuções); lista de stash vazia após o `pop`. A árvore de C (`2606bb3a…`) é a mesma.

**Logs comparáveis diretamente antes/depois** (`03_externos/logs/` × `03_externos/rerun/logs/`): `T70L_Tests.log`, `sonda.log` e `pontes_orig.log` byte-idênticos (`cmp`) entre a primeira rodada (13:19–13:25Z, em torno do incidente) e a repetição (13:26Z em diante, após a restauração); o `.olean` externo `T70L_Tests.olean` idêntico (`cmp`). `conferir70.py sonda`/`pontes` PASS nas duas rodadas.

**Conclusões que vêm de um único registro:** os `.olean` dos três módulos promovidos em `clone/Phase3/.lake` foram construídos uma só vez, pelo build dirigido (13:14–13:18Z, **antes** do incidente), e não foram reconstruídos nem tiveram hash registrado antes/depois; a repetição dos externos os leu, mas isso só mostra que os externos deram o mesmo resultado, não que os binários foram comparados. O rebuild integral (13:18–13:42Z) correu numa cópia exportada da árvore do índice **antes** do incidente e produziu os seus próprios binários, cujos hashes também não foram registrados nem confrontados com os do clone; binários não são entregáveis. O que fica provado por registro é: a árvore de origem foi a mesma (`2606bb3a…`) nas três cópias (clone, exportação, terceira cópia reconstruída do bundle) e os logs de compilação e de inspeção são os entregues.

**Redação substitutiva (§6, parágrafo final):** "Comparáveis antes/depois: árvore do índice, bytes dos quatro caminhos, diff do índice e `conferir70.py index` (iguais); logs e `.olean` dos externos (byte-idênticos nas duas rodadas). De registro único: os `.olean` dos módulos promovidos no clone (build dirigido anterior ao incidente, sem hash antes/depois) e os da segunda cópia (não confrontados com os do clone). Nenhum objeto Git foi perdido; o stash foi descartado após o `pop`."

**Separação de enunciados para a exposição futura (DOC):**
- Em **C** está `opNorm_T_le : ‖T‖ ≤ 1` (e `norm_T_apply_le`). A **igualdade** `‖T‖ = 1` é consequência dedutível via `T_ω` e `norm_ω` (que estão em C), mas o teorema que a enuncia, `T4_opNorm_T`, é **externo** (`T70L_Tests.lean`), não resultado de C.
- `‖Tᵏ‖ = 1` para todo `k` é a ponte **externa** P4 (`T70L_Pontes.lean`), compilada mas não promovida.
- P6 (`|cov| ≤ ‖T − PH‖ ≤ q`) é externa e **não** produz `cov ≠ 0`; em C, `CovPos` é apenas a proposição `0 < cov` para a medida indicada, sem quantificação em `β`, sem testemunha e sem prova; `detector_X`, `T_ne_PH_of_cov_ne_zero`, `pow_T_J_X_ne_PH_of_cov_ne_zero` e `witness_of_CovPos` são identidades e implicações condicionais já compiladas; `cov_zero_of_beta_zero` é a única afirmação não condicional sobre o valor da covariância, em `β = 0`.

**Impacto:** documental (delimitação). Veredito sobre C: inalterado.

## 5. Síntese

| Item | Classificação | Muda o veredito sobre C? |
|---|---|---|
| S-1 inventário de comentários (4 docstrings + 1 título, não 3) | documental | não |
| S-2 contagens projeto × dependências; 29 listas vazias; dirigido 3/104, 102 blocos, 1.568 | documental | não |
| S-3 "idêntica" → "mesmos valores nos campos comuns" | documental | não |
| 4 delimitação da evidência do incidente; separação `≤ 1` / `= 1` / P4 / P6 | documental | não |

Nenhum original foi alterado. Sem patch, sem pacote novo. **HARD STOP em C.**
