# ERRATA 69-L-C1 — retificações documentais aos registros da construção da Pedra 69 (A, A-C1 e L)

**Autor:** Claude Code (instância construtora da 69-A e da 69-L) · **Data:** 2026-12-29 · **Objeto de referência:** candidato C = `92e6896fce34c1d45504a5b7063643cde86ed297`, pai S68 = `6b0fe0d833393aba69009f98ba1442b71952d77c` — **não alterado**. Nenhum arquivo original é regenerado; esta peça só retifica textos, por documento, com linha e hash. Sem Lean, Git, rede ou execução de scripts arquivados.

## 0. Custódia documental

- Transporte `PEDRA69_PARA_FABLE_69-L-C1.zip`: 7.777.206 bytes, SHA-256 `caa1f6fe7f8249b48b7d0a8700c0338e19f19007810d79d873c7654d3b117f1e` (a mensagem de Ju não trouxe o hash externo; registro o calculado); 8 arquivos; manifesto raiz 7/7 com cobertura exata, sem autoinclusão; CRC OK; nomes seguros e únicos.
- `ORIGINAIS/` (5): `ADENDO_69-A-C1.md` `189d6aac…` (7.608 B), `RELATORIO_69-L.md` `07fc18e5…` (8.601 B), `STONE69L_evidence.zip` `0748671f…` (424.170 B), `stone69_candidate.bundle` `f5fb0a48…` (18.862 B), `stone69_candidate.diff` `28d5824c…` (78.709 B): **todos byte-idênticos aos meus congelados**. O bundle foi apenas hasheado, não carregado.
- `REFERENCIA/PEDRA69_PARA_FABLE_69-A-C1_E_69-L.zip`: `8ab2d5cc…`, idêntico ao recebido na fita anterior; manifesto 15/15.
- Dentro do ZIP L: manifesto 57/57; cópias internas do relatório, do adendo, do bundle e do diff idênticas aos originais. Dentro da referência: `STONE69A_evidence.zip` `fd02e695…` idêntico ao entregue na 69-A; manifestos 124/124 (raiz) e 54/54 (`02_tentativas/`).
- Nenhuma divergência de identidade.

## 1. RELATÓRIO_69-L.md §2 — "build dirigido": separar contagens do projeto, externas e as duas leituras

**Original** (`RELATORIO_69-L.md`, §2, linha "Build dirigido dos seis"): "`lake build` dos seis alvos: 6 Built + 98 Replayed do projeto, 0 erros, 0 avisos; 109 certificados S69 …". **Aceito com correção.** "0 avisos" vale só para os **seis módulos novos**. Contagem completa do log arquivado (`STONE69L_evidence/02_build_dirigido/directed_build.log`):

| Grandeza | Valor |
|---|---|
| Projeto (`LatticeGauge`) | **6 Built** (os seis novos) + **98 Replayed**; 0 erros |
| Dependências (fora de `LatticeGauge/`) | **1.332 replays** (1.430 `Replayed` no total − 98 do projeto); 0 Built |
| Linhas `warning:` | 4.701 no total = **102 em 43 módulos antigos do projeto** (blocos herdados que o replay reemite) + **4.599 externas** (dependências); **0 nos seis módulos novos** |
| Inspeções (`#print axioms`) emitidas no dirigido | **1.456 = 1.347 dos 66 módulos antigos replayados que as contêm + 109 novas** (previsão da coordenação confirmada) |

Separação do **rebuild integral** (`04_rebuild_integral/rebuild_lake_build.log`): projeto **166 Built / 0 Replayed**, 0 erros; dependências 1.332 replays, 0 Built; `warning:` 4.713 = **114 blocos herdados em 48 módulos do projeto** (multiconjunto igual ao do build da base S68 na 69-A e à referência QA1-67) + 4.599 externas, **0 nos novos**; inspeções **1.893 = 1.784 + 109**. As contagens externas (replays e avisos de dependências) não constavam do relatório e ficam aqui registradas à parte.

**Texto substitutivo para a linha de §2:** "Build dirigido dos seis: 6 Built + 98 Replayed do projeto (1.332 replays de dependências à parte), 0 erros; avisos: 102 blocos herdados reemitidos por 43 módulos antigos e 4.599 avisos de dependências, 0 nos seis módulos novos; 1.456 inspeções emitidas (1.347 de módulos antigos + 109 novas), as 109 novas com nomes e listas idênticos aos da A."

**Significado das saídas do leitor herdado da 68** (`read_ci.py` da 68-P, saída em `00_custodia/rebuild_reader.txt` e `04_rebuild_integral/rebuild_leitura.txt`): a linha "`new module certs 275 …`" conta os **275 certificados dos oito módulos da Pedra 68**, que o leitor chama "new" por construção (foi escrito para a 68); **não** são os 109 da 69. A linha "`in-file map == rebuild68 map: False`" compara o mapa **global** (módulo, linha → nome, axiomas) do rebuild da 69 com o do rebuild da 68-L: é **esperadamente falsa**, porque o mapa da 69 tem 109 entradas a mais; a linha "`old 1509 == ref67: True`" confere os 1.509 da 67. O **confronto específico da 69** está em `00_custodia/rebuild_certificates.txt` (leitura própria em Python, robusta a apóstrofos): as 1.784 antigas iguais ao build da base S68 da 69-A **por módulo, linha, nome e axiomas** (`True`), as 109 novas com **nomes iguais aos da biblioteca da A e listas iguais às do integrador limpo da A** (`True`), censo 102 trio + 7 `{propext, Quot.sound}`, `sorryAx` ausente. No §3 do relatório, a frase "Leitor: `read_ci.py` da 68-P (leitura própria) + conferência nome a nome em Python" fica assim precisada: a conferência da 69 é a segunda; a primeira só atesta módulos, erros, blocos de aviso e totais.

## 2. RELATÓRIO_69-A-VIABILIDADE.md e ADENDO_69-A-C1.md §1 — recontagem das 18 tentativas pelas linhas `rc`

**Originais:** `RELATORIO_69-A-VIABILIDADE.md` ("Tentativas: 18 compilações guardadas (10 com erro, 8 finais)") e `ADENDO_69-A-C1.md` §1 ("18 compilações preservadas … (10 com erro, 8 finais …)"). **Corrigido.** Pelas linhas `rc=` dos 18 `out.log` (`STONE69A_evidence/02_tentativas/*/out.log`, iguais às de `05_matrizes/TENTATIVAS.tsv`):

- **9 falhas (`rc=1`)**: `contraction2`, `layers1`, `projection5`, `quotient3`, `quotient4`, `scalar1`, `tests1`, `tests2`, `translate1`;
- **1 sucesso intermediário descartado**: `quotient5` — `rc=0 seconds=13 errors=0 warnings=2`;
- **8 finais sem erro nem aviso** (`rc=0`, `errors=0`, `warnings=0`): `translate2`, `layers2`, `scalar2`, `contraction3`, `quotient6`, `projection6`, `tests3`, `int1`; cada fonte final (`01_fontes_finais/*.lean`) é **byte-idêntica** à fonte da sua última tentativa (8/8, conferido por `cmp`).

Total 9 + 1 + 8 = 18. A frase "10 com erro" contou `quotient5` como falha por ter sido substituído; ele compilou sem erro, com dois avisos de linter.

**Delta `quotient5 → quotient6`** (diff das fontes arquivadas, linhas 52–60): `mem_V`, `oneV` e `oneV_val` foram movidos para **antes** da linha `variable {G} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, com binders explícitos `{G : Type*} [MeasurableSpace G]`. Pelo texto dos dois avisos de `quotient5/out.log` ("automatically included section variable(s) unused in theorem `mem_V` / `oneV_val`: `[Group G] [MeasurableMul₂ G] [MeasurableInv G]`"), em `quotient5` as assinaturas elaboradas dessas declarações **incluíam** essas três hipóteses de instância não usadas; em `quotient6` elas **não** estão no escopo, logo as assinaturas elaboradas de `mem_V`, `oneV` e `oneV_val` perderam esses três binders. **Sim, o delta alterou hipóteses elaboradas** dessas três declarações (supressão de hipóteses de instância ociosas); enunciado matemático, provas e as demais 35 declarações do arquivo não mudaram. Não reelaborei tipos aqui: os tipos finais são os impressos pelo `#check @` nos logs do integrador (`04_integrador/W69_Integrator_clean.log`), e os tipos de `quotient5` não foram impressos em nenhum log arquivado — não os infiro.

**Alcance.** A contagem certifica as **tentativas preservadas** (cada compilação lançada por `ens_build.sh` grava fonte, `env.txt` e `out.log`); não há registro de compilações fora desse mecanismo e nada se afirma sobre elas.

## 3. ADENDO_69-A-C1.md §3 e §4; RELATÓRIO_69-L.md §0 e §2 — W69_Tests, "distância", majorantes

- **Adendo §3, linha 19** ("… já traz essa correção nas duas linhas; nenhuma outra linha difere do original (conferido por `diff`)"): **incorreto para o arquivo inteiro**. O `diff` entre a fonte final da A (`01_fontes_finais/W69_Tests.lean`) e a cópia do transporte L (`REFERENCIA/…/W69_Tests.lean` = `STONE69L_evidence/03_controles_externos/W69_Tests.lean`, a cópia usada nos controles) tem **três** linhas: 16 e 267 (comentários "squared norm") e **20** (`import W69_Projection` → `import LatticeGauge.WilsonReflectedProjection`). **Texto substitutivo:** "já traz essa correção nas duas linhas de comentário; além delas, só o `import` da linha 20 difere, trocado pelo módulo promovido." O §0 de `RELATORIO_69-L.md` (linha 16: "difere … só nos dois comentários de T9 e no `import`") já estava correto.
- **RELATÓRIO_69-L.md §2, linha 35** ("`bridge69_same_mean` (mesma média ⇒ distância contrai por `((q β)²)^n`)"): **impreciso.** O enunciado de `Pontes69.lean` (linhas 16–20) é `Bq(TnQ n x − TnQ n y, TnQ n x − TnQ n y) ≤ ((q β)²)^n · Bq(x − y, x − y)`: é a **diagonal de `Bq` aplicada à diferença**, isto é, o **quadrado** do comprimento induzido. Para a raiz (o comprimento induzido), o fator é **`(q β)^n`**. **Texto substitutivo:** "mesma média ⇒ a diagonal de `Bq` na diferença contrai por `((q β)²)^n` (o comprimento induzido, por `(q β)^n`)". Nenhuma norma de operador foi construída.
- **Adendo §4, linha 28** ("Fatores máximos no regime …"): **terminologia corrigida.** `729/25.000.000` e `27/5000` são **majorantes uniformes** no regime, obtidos de `q β ≤ q₀ = 27/5000` (`q_le_q₀`); não são máximos atingidos nem taxas ótimas, e não se afirma que `(q β)²` seja a melhor taxa de contração. **Texto substitutivo:** "Majorantes uniformes no regime (`q β ≤ 27/5000`): a cota centrada da diagonal usa `(q β)² ≤ 729/25.000.000`; o comprimento induzido, `q β ≤ 27/5000`; nenhum dos dois é apresentado como máximo atingido ou taxa ótima."

## 4. RELATÓRIO_69-A-VIABILIDADE.md — a sonda original da coordenação: contagens e modalidade

Pelos logs arquivados (`STONE69A_evidence/08_sondas/`), sem reexecução:

| Cópia | `#check` no fonte | Saídas resolvidas (nome seguido de ` :` à coluna 0) | Erros | `rc` |
|---|---:|---:|---:|---|
| `sonda_unchanged/Sonda69.lean` (SHA `f48af225…`) | 44 | **43** (todos menos `ρ`) | 1 (`#check @ρ`, linha 18: ambíguo `S68.ρ` × `Ext.ρ`) | 1 |
| `sonda_repaired/Sonda69.lean` (SHA `45fbc7d3…`, só a linha 18 → `#check @S68.ρ`) | 44 | **44** (incluindo `S68.ρ : ZLink → ZLink`) | 0 | 0 |

Comandos (44 em cada cópia) e resoluções (43 e 44) ficam assim separados. **Modalidade:** o relatório da A (linha 45) listou a sonda sob "**Apenas lido**"; a classificação é **imprecisa**: as duas cópias foram **executadas** (logs com `rc=1` e `rc=0`); "apenas lido" aplica-se ao texto da coordenação (`01_ROTA.md`, prototipagem) não transposto ao ensaio, não à sonda. **Texto substitutivo:** "Executado: a sonda `Sonda69.lean` sem alteração compila com 1 erro (`rc=1`; 43 de 44 `#check` resolvidos); a cópia reparada numa linha compila (`rc=0`; 44/44)."

## 5. Conclusão

Todas as retificações são **documentais** (contagens, modalidades, redação de uma ponte, terminologia de majorantes, uma frase de `diff` incompleta). Nenhuma toca fontes Lean, certificados, matrizes, bundle ou diff. **Nenhum impacto no candidato C = `92e6896fce34c1d45504a5b7063643cde86ed297`**, cujas 109 inspeções novas continuam 1:1 com a A e cujas 1.784 antigas continuam iguais à base S68. Nenhuma divergência substantiva encontrada.

Créditos: redação pela instância construtora (Claude Code); pontos levantados pela coordenação científica (GPT Astra / Can); coordenação humana Jucelha Carvalho.
