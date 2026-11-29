# RELATÓRIO 61-L — Construção local do quociente métrico dos perfis (candidato para QA1)

Construtor: Claude Fable 5.1 (Claude Code), sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Fita: FITA 61-L (Ju / coordenação, 29/11/2026). Execução: 2026-11-29, 09:48Z–10:20Z (UTC). Repositório: `consensusframework/yang-mills-mass-gap`.

**Resultado: candidato local APROVADO em todos os gates da fita.** Commit local **`bbff85082a694d9ca136b488e6d1a6973002c1bf`** na branch local `stone61`, parent único = base `3c91be1c44033638c9fd002ba6684ca5c736f10e`. Nenhum push, PR, tag, Release, Zenodo ou Pedra 62. HARD STOP para QA1 e Kimi sobre o mesmo candidato congelado. Todos os números foram computados nesta sessão.

## 1. Etapa Zero e custódia
- `origin/main` = `3c91be1c…`; tag histórica **`Zenodo-v60`** (Z maiúsculo, mantida como está, sem alias) → `3c91be1c…`; `Phase3/` tree `ffabe44339920053581a294929ab8a094d329b77`; manifesto `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`; `leanprover/lean4:v4.15.0`; 9/9 revisões. Nenhuma ref `stone61` (local ou remota) antes nem depois; 0 PRs abertos; árvore limpa. A bancada estava em `stone60-doc` (`01e0fbc7…`); `stone61` foi criada explicitamente a partir do SHA completo `3c91be1c…`.
- Entradas da A recomputadas: `RELATORIO_61-A-VIABILIDADE.md` 7.445 B `e7ad5fc3…3ab3`; `STONE61A_evidence.zip` 14.715 B `71d97d06…25b8` (manifesto interno 8/8, sem auto-inclusão, CRC OK); `T61A_quotient_tests.lean` 22.486 B `7a075c2e…ee87`, byte-idêntico à cópia interna. Originais preservados.

## 2. Escopo do candidato
Diff exatamente dois caminhos (+336/−1):

| caminho | status | modo | blob |
|---|---|---|---|
| `Phase3/LatticeGauge/ActivityProfileDampingOptimalQuotient.lean` | A (novo, 335 linhas; SHA-256 `fc8218c635f0cc775a82f88726211dc04e3054f98dc8f53cb2a268d611bbecf6`) | 100644 | `fa518c67090b504ce08d5590da657887ce3f8bf8` |
| `Phase3/lakefile.toml` | M (um glob acrescentado ao fim; 122 globs) | 100644 | `3eab9b4be8ab66d20628658b91024a9590ebcb97` |

Cadeia Q1–Q5 da A promovida com **23 declarações** de mesmo nome, mesmo gate e mesmo tipo (`evidence/declarations_matrix.tsv`: 23 `promoted-same-name`, 0 renomes, 0 ausentes): 19 `theorem`, 1 `abbrev` (`ProfileClass`), 1 `def` (`toClass`), 1 `noncomputable def` (`classFunctional`), 1 `noncomputable instance` (`instMetricSpace`); **22 `#print axioms`** (o `abbrev` sem comando próprio). Namespace `LatticeGauge.ActivityProfileOptimalQuotient`. Cabeçalho de proveniência no padrão da 60 (pergunta, enunciado, rota, interfaces, limites). Testes, exemplos e `#check` fora da árvore.
- Q1–Q2: quociente de uma componente fixa; `toClass_eq_iff` (classes iguais ⇔ fatores efetivos iguais em todo polímero); `instMetricSpace` = instância da Mathlib; `dist_toClass : dist (toClass x) (toClass y) = optimalDist x y` (= `minCost` da 59); `toClass_ne_iff`. Sem extensão a pares fora da componente.
- Q3: `classFunctional := SeparationQuotient.lift (functional …) (…)` com a boa definição por `functional_eq_of_dist_eq_zero` (60) + `Metric.inseparable_iff`; `classFunctional_toClass`; `omit` das quatro instâncias de medida/mensurabilidade, só o tipo de `profileExpectation` entra; nada sobre um valor determinar a classe.
- Q4–Q5: as duas cotas e os dois `LipschitzWith` com `twoTermConst`/`compactConst` da 60 e as mesmas hipóteses; continuidade uniforme e continuidade; as duas recuperações em representantes com os tipos da 60 (compatibilidade; a 60 é insumo; sem melhoria numérica, completude ou volume infinito).

## 3. Build dirigido e testes externos
- `lake build LatticeGauge.ActivityProfileDampingOptimalQuotient` (cwd `Phase3`, 09:52:56Z→09:53:39Z): rc=0; bloco do módulo com 22 `#print axioms`, 0 warnings, 0 errors (`logs/build_module.log`); 1 Built, 1.409 Replayed (imports do projeto + dependências).
- `tests/T61L_api_tests.lean` (185 linhas, SHA-256 `46ba2370…428a`; importa o módulo final, nada da API redeclarado): `lake env lean <arquivo>` rc=0, 0 erros, 0 avisos, 4 certidões padrão (`logs/T61L_api_tests.log`). Mapa em `evidence/tests_matrix.tsv`: T0 inferência de `MetricSpace` e `dist (toClass x) (toClass y) = dist x y`; **T1** perfis constantes 0 e 1 com `R = ∅`, `η₀ : Polymer N` parâmetro usado só para distinguir os perfis crus — `toClass x = toClass y ∧ x.prof ≠ y.prof` e igualdade de `classFunctional` e de `functional` sem hipótese analítica; **T2** classes distintas e `(1/4)·exp(−(n 0)/2) ≤ dist (toClass x) (toClass y)` na própria `dist`, sob `typedTouchesSupport η₀ R` e `typedTouchesSupport η₀ (r 0)` (incidências assumidas, não pertinência nem rede concreta; nada inferido sobre o funcional distinguir as classes); **T3** `rfl` entre as recuperações e os teoremas da 60 (irrelevância de provas: compatibilidade de tipos, não identificação de derivações); **T4** 12 `#check` (API, as duas constantes, as duas recuperações e as duas cotas da 60 lado a lado).

## 4. Rebuild integral limpo e auditoria
- `rm -rf .lake/build && lake build` (122 oleans do projeto removidos — os 121 da base e o do build dirigido; dependências pinadas mantidas em `.lake/packages`, compiladas de fonte uma vez na preparação da bancada em 60-A), processo destacado `logs/run_full_clean.sh`, 09:54:30Z → 10:09:40Z, **rc=0** (`logs/build_full_clean.log`).
- Projeto: **122 Built, 122 nomes únicos, 0 Replayed**; dependências 1.332 Replayed / 0 Built (contadas à parte); 0 erros; 122 oleans resultantes.
- Manifesto antes/depois idêntico (`c376bbe9…1227`), `git diff` limpo no manifesto, 9 revisões.
- Avisos vs baseline **QA1-60 autenticada** (`build_full_clean.log` SHA-256 `69302a215a600d8d7554c3bd8548846069c36342b05c81699eb791dbf2f08e38`, extraído de `docs/audits/stone60/packages/QA1_60_evidence.zip` na base, com o manifesto da pasta 12/12 e o interno 39/39 verificados): blocos integrais do projeto **114 / 114, multiconjunto igual, 113 pares arquivo:linha; 0 em `ActivityProfileDampingOptimalQuotient`**. Blocos de dependências: baseline 0, candidato 4.599 — reapresentações do Mathlib compilado de fonte nesta bancada, não do projeto (`evidence/warnings_block_comparison.txt`).
- Certificados no build: **433 = 411 + 22** saídas, 433 nomes distintos, 153 listas multilinha recompostas até o colchete final, todas `[propext, Classical.choice, Quot.sound]`, **sem sorryAx** (`evidence/certs_full_build.tsv`); as 22 do módulo nomeadas (bloco `[5959/5960] Built … OptimalQuotient`: 22 prints, 0 warnings, 0 errors). Saídas dos testes (4) não somadas.
- Higiene: nenhuma ocorrência de `sorry|admit|^axiom|native_decide|set_option|nolint|unsafe|implemented_by|maxHeartbeats`; `git diff --check` limpo; modos 100644; workflow, manifesto, toolchain, licenças, docs e auditorias inalterados; 121 módulos anteriores byte-idênticos.
- Contagens pelo método do README (`evidence/hygiene_and_counts.txt`): candidato **122 módulos / 40.808 linhas / 1.949 linhas de declaração / 433 comandos**; base 121 / 40.473 / 1.927 / 411. Módulo: **23 declarações reais** e **22 linhas reconhecidas** pelo regex (casa `abbrev`, não casa `noncomputable instance`); o +22 nas linhas de declaração (1.927→1.949) e os +22 comandos (411→433) são coerentes.

## 5. Commit, custódia e entregáveis
- Commit `bbff85082a694d9ca136b488e6d1a6973002c1bf`; parent `3c91be1c…` (único); root tree `732c5d4776750b65be3241d177a7ff829ae5f039`; `Phase3/` `f7e04518e81d134771fc453f3b8e10b4b9e29640`; `Phase3/LatticeGauge/` `0470c4872550ba06b0eab536af5233d7dc5b8b9a`; identidade do ambiente (`Claude <noreply@anthropic.com>`, `gpgsig` SSH presente, não autenticado — sem `allowedSignersFile`), trailers `Co-Authored-By: Claude Fable 5.1` e `Claude-Session`. Objeto e árvores em `git/`. Árvore limpa após o commit; nenhuma ref remota `stone61`.
- Bundle `stone61_candidate.bundle` (`3c91be1c…..stone61`): `git bundle verify` OK; em checkout separado (`git clone --no-checkout` + `git fetch <bundle>`): SHA reconstruído `bbff8508…`, tree `732c5d47…`, parent `3c91be1c…` — iguais; arquivos do checkout com SHA-256 iguais aos da árvore de trabalho.

| arquivo | bytes | SHA-256 |
|---|---|---|
| `STONE61L_evidence.zip` | 291814 | `682b476fc3f55aca95da6929392ad2afebc641cc663eab1a950960e599aca0f1` |
| `stone61_candidate.bundle` | 6639 | `a7fb7b8b3ed2a5ed5839baa2f85d0e03d3e179d35eb0e8af83fa1d0f2417d7e5` |
| `ActivityProfileDampingOptimalQuotient.lean` (fonte avulso) | 18928 | `fc8218c635f0cc775a82f88726211dc04e3054f98dc8f53cb2a268d611bbecf6` |
| `stone61_candidate.diff` | 28463 | `3db2ec2f4d13fed7737c87ef0390e2558271e376f80d1556268a74996ec6971b` |
| `declarations_matrix.tsv` | 1653 | `2658cd6e2641d8d35fed4bc30efd627800a1b38b119820bae83e29f0bb609e41` |
| `tests_matrix.tsv` | 1865 | `7f1282853c3ce11ff83d4d33623173e0230377d8329f77120915510faf115d1e` |

ZIP: 47 entradas = 39 arquivos + 8 diretórios; manifesto interno `SHA256SUMS_61L.txt` **38/38** (cobertura exata, sem auto-inclusão), CRC OK; cópias avulsas byte-idênticas às internas. Conteúdo: `source/` (módulo, lakefile, diff), `tests/`, `logs/` (dirigido, integral + meta e script, testes, manifesto pré/pós e revisões), `evidence/` (matrizes, certificados dos três logs, comparação de avisos, higiene/contagens, ambiente, remotos antes/depois), `git/` (objeto, árvores, show, refs, status, bundle + verify + reconstrução), `tools/` (`certs.py`, `compare_warning_blocks.py`), `baseline/` (log QA1-60 identificado).

## 6. Falhas de tentativa, modalidades e limites
- Na A, uma única falha (o `example` de inferência exigia `noncomputable`); na L, nenhuma: módulo, testes e rebuild fecharam na primeira tentativa.
- Modalidades: construtor executou Lean (build dirigido, rebuild integral, testes); a coordenação conferiu a A documentalmente; QA1 e Kimi ainda virão sobre `bbff8508…`.
- Divergências de contagem: nenhuma. Observação para a QA1: 23 declarações vs 22 linhas do regex (idem ao caso 49/50 da 60, mas aqui o `abbrev` conta e a instância não).
- Não reivindicado: melhoria de constante, completude do quociente, volume infinito, que um único valor do funcional determine a classe.

HARD STOP no candidato local.
