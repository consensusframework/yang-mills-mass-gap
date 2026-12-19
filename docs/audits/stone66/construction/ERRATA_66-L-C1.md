# ERRATA 66-L-C1 — esclarecimento de registros da 66-L e leitura da proposta editorial D-1

Documental, sobre os anexos, em pasta nova. **Nenhum original foi editado**: `RELATORIO_66-L.md`, `ADENDO_66-A-C1.md`, as matrizes e o `STONE66L_evidence.zip` permanecem como entregues. Nenhum repositório foi aberto, nenhum Lean executado, nenhum remoto consultado, nenhum patch aplicado ao candidato. **C = `74a4ed7325f6dee9fdf504b55064fd99360def15` permanece intacto.**

## 1. Custódia

- Transporte `PEDRA66_PARA_FABLE_66-L-C1.zip`: 5.972.996 B, SHA-256 `fc2ac15f48f0d5be8afb2f99229c7b00a90ca502bb3f78d837b1245c4c5bc84f`; CRC OK; `MANIFESTO_SHA256.txt` 9/9, cobertura exata (todos os arquivos menos o próprio manifesto, nenhum a mais).
- `BASE_ORIGINAL/PEDRA66_PARA_FABLE_66-L.zip` = transporte da 66-L (SHA-256 `a21d24dbf8a8931c3e3141f719f31c33dbb09a6c6c05c595d27f93f5cd1b3463`, manifesto 9/9 conferido na 66-L).
- Os cinco avulsos de `ORIGINAIS/` são byte-idênticos aos meus entregues (adendo, relatório, ZIP, bundle, diff).
- `STONE66L_evidence.zip`: CRC OK; manifesto raiz **59/59** (59 arquivos além do manifesto); aninhado `03_controles` **15/15**; cópias internas do adendo, do bundle e do diff iguais às de fora. Nenhum script arquivado foi executado.

## 2. Errata (ponto a ponto)

### D-2 — universo de contagem (§§4 e 5 do RELATORIO_66-L) — **ACEITO, com precisão**

Recontagem por escopo nos dois logs distribuídos:

| Log | Built `LatticeGauge.*` | Replayed `LatticeGauge.*` | Replayed externos (`Mathlib.*`) | Blocos `warning:` em arquivos `LatticeGauge/` | Blocos `warning:` externos | Saídas `#print axioms` (todos os escopos) |
|---|---:|---:|---:|---:|---:|---:|
| `05_rebuild_limpo/rebuild_full.log` | **146** (146 distintos) | **0** | 1.332 | **114** (0 nos seis módulos novos) | 4.599 | **1.289** |
| `04_build_dirigido/build_six.log` | **6** | **80** (módulos anteriores do projeto, do cache) | 1.332 | 102 (0 nos seis) | 4.599 | 917 |

- Leitura: "146 Built / 0 Replayed" (§5) vale **para o projeto `LatticeGauge`**; o mesmo log traz 1.332 replays **de dependências externas** (Mathlib), que não são módulos do projeto. No build dirigido (§4), "6 Built" é do projeto e os 1.412 replays são 80 do projeto anterior + 1.332 externos. O §4 do relatório diz "o log inclui os replays da cadeia de dependências (avisos de Mathlib/v65 herdados)" sem dar esses números; ficam aqui delimitados.
- Os **114 blocos herdados** são os blocos `warning:` que nomeiam arquivos `LatticeGauge/` (multiconjunto igual ao do log QA1-65); os 4.599 blocos externos são avisos de Mathlib replayados e **não entram** nesse critério; **0 blocos** nos seis módulos novos, nos dois logs. No build dirigido só 102 dos 114 aparecem porque apenas 80 módulos anteriores foram replayados.
- As **1.289 certidões** são saídas de `#print axioms` (1.017 herdadas + 272 novas); replays, avisos e certidões são três unidades distintas e **não foram somados** em nenhuma afirmação do relatório; a tabela acima torna isso explícito. Impacto: nenhum no mérito.

### D-3 — fotografia da matriz — **ACEITO; complemento único para as 272 linhas**

- `07_matrizes/MATRIZ_A_L_66L.tsv` (SHA-256 `35049c2e9191b17f4ad0cec185d97f603dd7217f5722763d7d205bf631d0a5c5`): a coluna `gates` (11ª) tem **um único valor** nas 272 linhas, terminando em "full rebuild (pending at matrix time)". Isso reflete o **instante de geração** (a matriz foi gerada com o rebuild integral em curso, após o build dirigido e a sonda).
- **Complemento válido para as 272 linhas, não aplicado à matriz**: o rebuild integral terminou com `rc=0` (`05_rebuild_limpo/rebuild_full.rc`, SHA-256 `93ff7811a209e2a8479230bbb9b6bc19f7f311d3af383ec350c1db2a7e7d5494`), log `05_rebuild_limpo/rebuild_full.log` (SHA-256 `c879f990baa519ae8a5dbeb47b58388db0baa9fd46acee230c4843b215fe98ff`); leitor próprio `rebuild_reader.txt` (`184fec9c22042007fd39d9f72a4c19ade00ea5cc61f74256ec2ddaaae7b76574`) **VERDICT: PASS**; controle da coordenação `conferir66_limpo.log` (`7b8673255be2d9799f2477647ed3fb35c707ca75d8081f3df8bd787a816f32f1`) **"PASS 146/0; 114 blocos; 1289 nomes = 1017 anteriores + 272 do núcleo"**; as 272 certidões novas localizadas nos seis módulos com listas iguais às da A, nome a nome (`00_custodia/axioms_six_vs_A.txt` para o build dirigido; `rebuild_reader.txt` para o rebuild).
- **Vínculo com C**: o rebuild foi feito em cópia limpa com árvore `35b4861b43638b6b94afa1cd4fdabe5c4c67f9a3`, que é a árvore do commit C (`06_reconstrucao/RECONSTRUCTION.txt`, `00_custodia/commit.txt`). A matriz não foi substituída e o build não foi repetido.

### Localização dos arquivos (§§1 e 4) — **ACEITO**

- `state/clean_clone_S.txt`, `state/cache_origin.txt`, `state/axioms_six_vs_A.txt` (e, por extensão, `state/*`) são caminhos da pasta de trabalho; no ZIP distribuído estão em **`00_custodia/`** (`00_custodia/clean_clone_S.txt`, `00_custodia/cache_origin.txt`, `00_custodia/axioms_six_vs_A.txt`, `00_custodia/remote_zero.txt`, `00_custodia/conferir66_a.log`, `00_custodia/commit.txt`, `00_custodia/final_refs.txt`). `read_rebuild.py`, `promote.py`, `package_evidence.sh` estão em **`08_ferramentas/`**; `ctrl/` do §4 corresponde a **`03_controles/`** (`efetivos/`, `logs/`, `T66L_Pontes.repair.diff`, `ENV.txt`, `SUMMARY_run1.txt`, `SUMMARY_run2.txt`).
- Distinção: **artefatos reproduzíveis** — fontes promovidos (`02_fontes_promovidos/`), bundle e diff (`01_candidato/`), controles originais e efetivos (`03_controles/`), ferramentas (`08_ferramentas/`), matrizes (`07_matrizes/`); **relatos de ambiente** — logs de build e de controles, `ENV.txt`, `*_env.txt`, `cache_origin.txt`, `clean_clone_S.txt`, `remote_zero.txt`, `final_refs.txt`, `RECONSTRUCTION.txt` (registram o que ocorreu numa bancada, não se reexecutam a partir do pacote).
- P4: o relatório diz "reparo em cópia privada, uma linha"; o diff `03_controles/T66L_Pontes.repair.diff` acrescenta **duas linhas**: um comentário e a linha de prova `simp only [] at hs`. Formulação precisa: **uma linha de prova mais um comentário, em cópia privada (`03_controles/efetivos/T66L_Pontes.lean`), não no candidato**; `T66L_Pontes.lean` original preservado em `03_controles/originais/`. Impacto: nenhum no mérito.

### D-1 — proposta editorial (`PROPOSTA/PROPOSTA_66_D1.patch`, `PROPOSTA/BLOBS.tsv`) — **LIDA, NÃO APLICADA; parecer favorável, com uma ressalva de forma**

- Alvo: `Phase3/LatticeGauge/WilsonSingleLinkLaw.lean`, docstring da linha 442, acima de `measure_inter_eq_integral_K` (enunciado nas linhas 443–446). Blob de C `30efa02439ea13f2424d57ee7f0b1213ba708f0f`, 28.064 B, SHA-256 `7956fd0f…7987` — confere com `02_fontes_promovidos/` e com `BLOBS.tsv`.
- Leitura literal do enunciado (linha 446): `(μ (A ∩ B)).toReal = ∫ U, ind B U * K μm β χ ℓ (ind A) U ∂μ`. O comentário atual (linha 442) diz `μ (A ∩ B) = ofReal (∫ 1_B · K ℓ 1_A dμ)`: usa `ofReal` do lado da medida, enquanto o teorema está formulado com `toReal` do lado real. **A observação da coordenação procede**: o comentário não reproduz o enunciado, e passar de uma forma à outra exigiria condições (não negatividade da integral e finitude da medida) que o docstring não deve pressupor.
- A redação proposta (`(μ (A ∩ B)).toReal = ∫ U, ind B U * K μm β χ ℓ (ind A) U ∂μ`) **reproduz literalmente os dois lados do enunciado**; **não altera hipóteses, tipo nem prova** (o patch muda apenas a linha 442, um comentário; +24 bytes).
- Conferência dos blobs em **cópia de rascunho** (`lc1/scratch`, fora do candidato e fora de qualquer repositório): o patch aplica limpo e produz blob `f59623b5b23d638eaeb3566f0820c081dc96aca9`, 28.088 B, SHA-256 `5c8d013033dd640da3d889dd68b17f1ccadbd63df4c75afad20d232497981938` — **iguais aos de `BLOBS.tsv`**. Nada foi aplicado ao candidato; D-1 **não** está aplicado.
- Ressalva de forma (não impede): a proposta mantém a frase "For local events `A` and an exterior local event `B` (not reading `ℓ`)"; a hipótese formal é `hℓt : ℓ ∉ t` com `IsLocalEvent B t`, o que a frase descreve corretamente. Nenhuma outra ocorrência de `ofReal` em docstrings dos seis módulos foi apontada pela fita; não as examinei nesta rodada (fora do escopo pedido).
- Cabeçalhos sem identificação de modelo: registro existente aceito pela coordenação; nada a alterar.

## 3. Síntese

- **Mérito da construção**: nenhum item muda o mérito; os quatro pontos são de delimitação de contagem, fotografia temporal, localização de arquivos e precisão de um docstring.
- **Ressalva à proposta D-1**: nenhuma de mérito; parecer favorável à aplicação numa etapa editorial posterior (66-P/DOC), com a ressalva de forma acima; D-1 **não aplicado**.
- **C permanece intacto**: `74a4ed7325f6dee9fdf504b55064fd99360def15`, pai `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`, árvore `35b4861b43638b6b94afa1cd4fdabe5c4c67f9a3`, blob do módulo em questão `30efa02439ea13f2424d57ee7f0b1213ba708f0f`, sem alteração.

**HARD STOP documental.**
