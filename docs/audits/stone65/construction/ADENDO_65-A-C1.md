# ADENDO 65-A-C1 ao RELATÓRIO 65-A-VIABILIDADE

Instância construtora (Claude Fable 5.1, ambiente Claude Code). Data: 2026-12-17 (UTC). Adendo documental ao `RELATORIO_65-A-VIABILIDADE.md` (15.040 bytes, SHA-256 `20cf19f4…eb11c`), preservado intacto; refere-se à `01_LEITURA_DA_COORDENACAO.md` da FITA 65-L. Nenhum fonte do ensaio foi reescrito por causa deste adendo. Cada item traz fonte, precisão, impacto, escopo e a posição do autor, verificada sobre o material original (`STONE65A_evidence.zip`, SHA-256 `4694d8d0…78ef`) e sobre os tipos impressos pelo integrador, não só sobre cabeçalhos.

## C1.1 · §3 — censo

- **Fonte**: `src/*.lean` do pacote de evidências; `matrices/MATRIZ_65A.json`.
- **Precisão (confirmada)**: a soma de linhas LF dos sete fontes de ensaio é 319 + 238 + 202 + 237 + 312 + 398 + 200 = **1.906** (todos terminam em LF; contagem por bytes `\n`), não 1.905 como escrito no §3; o integrador (503 linhas) fica fora. Os cinco fontes de produção somam **1.308** linhas antes das novas aberturas e dos comandos de inspeção da 65-L. As 237 declarações explícitas repartem-se em **164 de núcleo** (135 `theorem`, 11 `def`, 9 `noncomputable def`, 4 `abbrev`, 3 `instance`, 2 `structure`) e **73 de testes** (53 `theorem`, 15 `def`, 3 `noncomputable def`, 2 `instance`); o §3 somava os tipos globalmente (188 teoremas) sem separar núcleo e testes. Os 11 nomes gerados inspecionados são os **dois construtores** (`Regime.mk`, `Code.mk`) e as **nove projeções** (`Regime.hβ`, `.mχ`, `.hχabs`, `.hsmall`; `Code.b`, `.r`, `.mb`, `.mr`, `.left`); não é um inventário de todos os auxiliares que o Lean gera (por exemplo `.rec`, `.casesOn`, `.noConfusion`, equações de definição).
- **Impacto**: nenhum sobre provas ou tipos; corrige um número (1.905 → 1.906, vindo de uma contagem feita antes da nomeação das duas instâncias de `S65_TestsSign`, que acrescentou uma linha) e precisa o vocabulário.
- **Escopo**: documental. **Posição**: aceita.

## C1.2 · §2 — onde entra `StandardBorelSpace G`

- **Fonte**: tipos impressos (`clean/logs/S65_Integrator.log`, `MATRIZ_65A.json`), não os `variable` de seção.
- **Precisão (confirmada)**: o binder de seção `[StandardBorelSpace G]` só entra no tipo das declarações que o usam. `muInf` é a definição direta `lam μm hR` e **não** carrega `StandardBorelSpace G` no tipo elaborado (`@muInf : {G} → [Group G] → [MeasurableSpace G] → [MeasurableMul₂ G] → [MeasurableInv G] → (μm) → [SigmaFinite μm] → [IsProbabilityMeasure μm] → {β} → {χ} → Regime β χ → Measure (Ω G)`). As declarações cujo tipo impresso contém `StandardBorelSpace` são 19: `exists_code`, `cover_of_standardBorel`, `hasLocalLaw_muInf`, `muInf_isProbabilityMeasure`, `muInf_local`, `muInf_local_toReal`, `isProjectiveLimit_muInf`, `existsUnique_measure`, `eq_muInf_of_hasLocalLaw`, `muInf_map_T`, `muInf_preimage_T`, `integrable_muInf`, `integral_muInf`, `integral_muInf_const`, `integral_muInf_const_eq`, `integral_muInf_ind`, `integral_muInf_fZ_corr`, `Tests.T9_invariance` e a instância `Tests.Sign.instStandardBorelSpaceSign`; a lista da coordenação está contida nela. `HasLocalLaw.map_T` (a lei local é preservada pela imagem direta por `T v`, para qualquer medida com a lei local) é distinto de `muInf_map_T` (a igualdade `muInf.map (T v) = muInf`, que usa a unicidade e portanto a existência boreliana padrão) e não carrega `StandardBorelSpace`. "Sem hipótese de invariância de `μm`" significa exatamente isso: `μm` continua probabilidade σ-finita, com as instâncias mensuráveis do grupo; nenhuma invariância adicional de `μm` é pedida. Com `Code G` explícito há a rota `existsUnique_of_code`, `hasLocalLaw_lam_of_code`, sem instância boreliana. Sem código e sem instância boreliana padrão restam os resultados condicionais e o critério `cover_iff_exists_projectiveLimit`; **não** há prova de impossibilidade nesse caso.
- **Impacto**: nenhum sobre provas; o §2 do relatório descrevia corretamente que `[StandardBorelSpace G]` "só entra em `cover_of_standardBorel`, `muInf_*`, `existsUnique_measure`, `integral_muInf*` e nos testes T9/T10 instanciados", mas a lista exata, pelos tipos, é a de 19 nomes acima (inclui `exists_code` e exclui `muInf`).
- **Escopo**: documental. **Posição**: aceita.

## C1.3 · §5 — alcance dos controles

- **Fonte**: `src/S65_Tests.lean`, `src/S65_TestsSign.lean`, tipos impressos.
- **Precisão (confirmada)**: `T2_two_windows` recebe `hst : s ⊆ t`, que inclui o caso estrito sem o exigir; `T2_incomparable` aceita três ligações quaisquer `l₀ l₁ l₂` e conclui a igualdade das massas nas janelas `{l₀, l₁}` e `{l₀, l₂}`: cobre a situação pretendida, mas **não demonstra** que as duas janelas escolhidas são incomparáveis (isso é objeto da ponte P4 da 65-L). Em T8, a ausência de janela comum do teste genérico (`T8_no_common_window`) vale **sob `Function.Surjective h`**; o exemplo em sinais (`T8_example`, com `hsign`) esvazia em `n = 2` (`T8_example_C2_empty`) e é um exemplo da forma do teorema F1d, **não** uma comprovação de ausência de suporte comum (em sinais `h` não pode ser sobrejetiva em `ℕ`). `T9_two_solutions_agree` vale para família `Bs` arbitrária, não apenas para a de T7. As combinações P4–P6 são instâncias externas adicionais, propostas pela coordenação para a 65-L.
- **Impacto**: nenhum sobre teoremas; a tabela do §5 descrevia os controles como "provados" (correto) sem explicitar esses alcances.
- **Escopo**: documental. **Posição**: aceita.

## C1.4 · §3 e §6 — tentativas e igualdade de bytes

- **Fonte**: `attempts/*.lean`, `logs/*.log`, `clean/REBUILD.log`, `clean/logs/S65_Integrator.log`, `logs/S65_Integrator_try2.log`.
- **Precisão (confirmada)**: das 24 tentativas preservadas, **8** têm `rc=1` (Windows 1–3 e 5; Limit 1 e 3; Tests 1; TestsSign 1). Em Windows, a **quinta** tentativa falhou por erro do comando (`input file … must be contained in root directory`, saída `.olean` sem `--root`), não por erro de prova; os fontes das tentativas 4, 5 e 6 são idênticos. O §6 do relatório contou "Windows 4 (padrões `rw`…)" tentativas com erro: as de prova são **3** (1–3) e a quarta com `rc=1` é a de comando. O corpo bruto da saída do integrador final (`logs/S65_Integrator_try2.log` sem a linha de cabeçalho e as duas de rodapé do wrapper) coincide byte a byte com `clean/logs/S65_Integrator.log`; a igualdade de certificados do refazimento limpo vem dessa comparação de logs, documentada em `REBUILD.log` com os oito `rc=0`.
- **Impacto**: nenhum sobre provas; precisa a contagem do §6 (Windows: 3 erros de prova + 1 erro de comando) e explicita de onde vem a igualdade de bytes.
- **Escopo**: documental. **Posição**: aceita.

## C1.5 · rastreabilidade

- **Fonte**: `matrices/AUDITORIA_ENUNCIADOS_65A.md`, `tools/audit_statements65.py`, `state/logs_attempts_sha256.txt`, `SHA256SUMS.txt` do pacote.
- **Precisão (confirmada)**: o extrator de cabeçalhos corta o enunciado final de `isProjectiveMeasureFamily_ν` em `(α` porque o seu critério de corte é o primeiro `:=`, que aparece dentro de `(α := fib G)`; o cabeçalho completo nos fontes é `(hR : Regime β χ) : IsProjectiveMeasureFamily (α := fib G) (ν μm hR)` (final) contra `(hR : Regime β χ) : IsProjectiveMeasureFamily (ν μm hR)` (tentativas 1–3), e o tipo impresso é `IsProjectiveMeasureFamily (ν μm hR)` com `α := fun _ => G` inferido; o acréscimo só resolve a elaboração (a família de fibras não é inferível de `ν` porque `↑j` não é variável ligada), sem mudar o enunciado. No inventário auxiliar `state/logs_attempts_sha256.txt`, as entradas `logs/C0_API_v64_try1.log`, `logs/C1_Cantor_try1.log` e `logs/Probe_core.log` referem-se a arquivos que no ZIP estão em `controle/` e `probe/`; os três hashes batem nos caminhos realocados (`97eab2e9…`, `503af90a…`, `aeeb062c…`). O manifesto raiz do pacote está correto (94/94, cobertura exata, manifesto aninhado `fita/SHA256SUMS.txt` incluído).
- **Impacto**: nenhum sobre provas; o inventário auxiliar é redundante com o manifesto raiz e foi gerado antes da realocação dos arquivos no pacote.
- **Escopo**: documental. **Posição**: aceita.

## Conclusão

Os cinco itens se confirmam; nenhum toca provas, tipos, hipóteses ou custódia; nenhum indica enfraquecimento. A construção local da 65-L pode prosseguir com os fontes finais de A inalterados nos corpos. A classificação dos testes acima não é alegação de defeito de teorema.
