# RELATÓRIO 63-L — candidato local da Pedra 63 (construção)

**Data:** 2026-12-15. **Fita:** `00_FITA_63-A-C1_E_63-L.md` (transporte `PEDRA63_PARA_FABLE_63-L.zip`, 3.461.016 B,
SHA-256 `6f7329cafb9ddcc7c00069232c1dd15b4a1aa6c93e12585e16ad9a44f0e4f318`, manifesto 8/8).
**Base:** F = `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` = `main` = tag `zenodo-v62` (conferida por `ls-remote` antes e depois; remoto só leitura).
**Resultado:** C1 fechada (67/67); candidato local **congelado**, sem push, PR, CI remoto, tag ou Release. HARD STOP.

## 1. Recepção e controles (Estágio 0)
Transporte 8/8; `STONE63A_evidence.zip` 33/33 (`6c66c182…`), transporte da 63-A 8/8, J2 29/29; adendo avulso = interno;
`src/T63A.lean` = tentativa 3; `j2/J2Body.lean` = `T_J2_ALL.lean` menos as 32 inspeções; `controle/T63A_C1_checks.lean`
com prefixo byte-idêntico a `src/T63A_checks.lean`. Bancada: toolchain Lean 4.15.0 (`11651562caae`), Lake 5.0.0, manifesto
`c376bbe9…`, 9 pins = `pins_v62.tsv` (`environment/environment.txt`). 0 PRs; nenhum ref `stone63` local ou remoto.

## 2. 63-A-C1 (Estágio 1)
`ADENDO_63-A-C1.md` (7.285 B, `9d55b76a…`) confirma os cinco pontos: censo 67 (regex ASCII omitiu `τ`); controle completo
em execução nova sobre F (`J2Body` recompilado em diretório privado, rc=0, 3m03s; `T63A_C1_checks` rc=0, 58,072 s;
`ler_63.py c1` → 67 nomes, `τ: [propext, Quot.sound]`; `historico` → 66, τ ausente); T6–T8 (assinatura efetiva × uso
matemático; corrigidos na L); docstrings e ordem de `shiftAll`; tempos 11,594 / 20,882 / 13,155 / 49,080 s. `J2Body` não
vaza: nenhum `import J2Body` na árvore (grep), usado só no controle.

## 3. Construção (Estágio 2)
Clone limpo em F, branch `stone63`. Exatamente **cinco** módulos novos em `Phase3/LatticeGauge/` e os cinco globs
acrescentados **ao fim** da lista de `Phase3/lakefile.toml` (1 linha). Nenhum outro arquivo tocado.

| Módulo | Namespace | Origem | `#print axioms` |
|---|---|---|---|
| ActivityWindowTransport | `ActivityWindow` | J2Body: J2A | 64 |
| SquareWindowSeparation | `SquareWindow` | J2Body: J2B, seção Box (sem Control/testes) | 30 |
| SquareWindowComparison | `SquareWindowComparison` | J2Body: J2C | 16 |
| SquareCorrelationComparison | `SquareCorrelation` | T63A: Objects, Recentre, Product, Compare | 49 |
| SquareCorrelationLimit | `SquareCorrelation` | T63A: Limit | 10 |

169 declarações promovidas (= 185 do roteiro − 16 externas), cada uma com exatamente um `#print axioms` (F, τ, ιM, ιN
incluídos); nenhum `#check`, teste, `sorry`, `admit`, axioma, `native_decide`, `unsafe`, `implemented_by`, `set_option`,
`nolint` ou aumento de limite nos módulos (grep no fonte final). Cabeçalhos em inglês com dependências, proveniência,
alcance e limites; docstrings de `sqLoop_agree_B` (`R+k ≤ B`) e `cinf` (`k ≥ 1`) corrigidas.

**Mudanças em relação às fontes A/J2** (todas na matriz `analysis/declaration_matrix_A_to_L.tsv`, 169 linhas, com
cabeçalho A e L lado a lado):
- 129 declarações: apenas renomeação de namespace.
- 31 declarações: `omit [...] in` com o escopo exato apontado pelo linter (instâncias de seção não usadas); sem mudança
  de enunciado além da remoção dessas instâncias do tipo elaborado.
- 9 declarações com hipótese **dispensável removida** (não usada em nenhuma prova; a cadeia de transporte é combinatória):
  `integral_eq_integral_window` (`mf`), `integral_eq_of_window_agree` (`mf₁`, `mf₂`), `polymerWeight_image`,
  `markedRawFamilyWeight_lift`, `activityRestrictedMarkedGas_transport`, `activityRestrictedPolymerGas_transport`,
  `activityRestrictedExpectation_transport`, `SquareWindowComparison.restricted_eq`, `SquareCorrelation.restricted_H_eq`
  (`{χ} (mχ : Measurable χ)` → `(χ : G → ℝ)`). Consequência registrada: a identidade de transporte do funcional restrito
  **não requer mensurabilidade de χ**. Nenhum enunciado foi enfraquecido; os chamadores passaram `χ` explicitamente.
- 2 renomeações de binders não usados dentro de provas (`ιN_injective`, `abs_c_sub_c_le_uniform`), sem efeito no tipo.
- Certificados: 168/169 iguais aos de A/C0; `agree_iff` passou de `[propext, Classical.choice, Quot.sound]` para
  `[propext, Quot.sound]` após o `omit` das instâncias não usadas (enfraquecimento do conjunto de axiomas, não do teorema);
  `τ` (roteiro: `A_CONFERIR`) certificado `[propext, Quot.sound]` em C1 e em L.
- O diff exato da primeira fatia aos módulos finais: `analysis/lint_fixes_slice_to_final.diff` (107 linhas alteradas).

## 4. Verificações
- **Builds dirigidos** 1–6 (todos os logs): 1 rc=0 com 20 lints; 2 rc=1 (5 erros meus de indentação/chamada ao remover
  hipóteses, corrigidos); 3 rc=0 com 12 lints; 4 rc=0, 6; 5 rc=0, 1; **6 rc=0, 0 erros, 0 avisos nos cinco módulos**.
- **Testes externos** `tests/T63L_api_tests.lean` (importa só os cinco módulos): tentativas 1–4 (erros: `sqLoop` da v62 é
  `List Step`, logo a correspondência é com `wilsonLoop χ U x sqLoop`; identidade `15/2−a = 7+(1/2−a)`; três lints de seção),
  **4: rc=0, 0 erros, 0 avisos**, 17,7 s. Conteúdo: os 16 externos do roteiro (Control: `cubeLinks`, `faceA`,
  `control_touches_both`, `control_not_separated` — negação da separação 2 da janela antiga; `test_R0`, `test_R2_k1_L7/L8`,
  `seam_depth`; T1–T5 de T63A); **T6** sem parâmetros de grupo/análise e provando também `2·3 = 6`; **T7** sem parâmetros;
  **T8** só com `{G} [Group G] [MeasurableSpace G] (μm) (M) [NeZero M] (β) (χ)`; correspondência com a v62 por igualdade de
  funções (`F χ x = fun U => wilsonLoop χ U x sqLoop`, `τ = translate dir2`, `c` = correlação truncada do par Wilson); os
  tipos efetivos dos 194 `#check @` (169 alvos + 25 externos) em `analysis/signatures_194_from_tests.txt`.
- **Controles extras**: (a) `eps_threshold`: ∀ε>0 ∃M₀ ∀M≥M₀ [NeZero M] ∀k≥1, 2k≤M → |c_M(k)−c∞(k)|<ε, com M₀ = 4R+3 de
  `exists_R_of_pos`, independente de k. (b) `M59_within_one_percent`: ∀k, 1≤k→k≤29→|c₅₉(k)−c∞(k)| < 1/100, via
  `abs_c_sub_cinf_le` (R=14) e `K_mul_E14_lt : K·E(14) < 1/100`, provado com `Real.exp_one_gt_d9`, `exp t ≥ 1+t`,
  `pow_le_pow_left₀` e a comparação racional por `norm_num`; a forma mínima `M59_KE14` (lado direito K·E(14)) também consta.
  Não é medida da correlação. Certificados dos 18 teoremas do arquivo: só subconjuntos de `{propext, Classical.choice, Quot.sound}`.
- **Rebuild limpo** (removido só `Phase3/.lake/build`): rc=0, 10 min 29 s, **130 Built / 0 Replayed**, 0 erros;
  **678 saídas de `#print axioms` = 509 herdadas + 169 novas**, 678 nomes distintos; todas com subconjuntos da tripla;
  0 `sorryAx`. 509 mapas herdados **idênticos** aos de `QA1_62_evidence/build_full_clean.log` (`448b494f…`, do ZIP
  `a7bd100e…` em F). Avisos `LatticeGauge/`: **114 = 114**, multiconjunto idêntico (ordenados, `cmp` igual), **0 nos
  cinco módulos**. `ler_63.py limpo` → “130/0; mapas 509 herdados + 169 novos”.
- **Contagens**: 130 módulos, 43.900 linhas (41.783 + 2.117), **2.195 linhas de declaração** pela regex do README (2.026 + 169).

## 5. Git
Commit único **`50dec45890f977c4d75d85f750292b76a330d63c`**, pai `57893cf2…`, árvore `c29c4925…`, `Phase3/` `f39cd2bf…`,
`LatticeGauge/` `0029b3a1…`; autor/committer `Claude <noreply@anthropic.com>`, cabeçalho `gpgsig` SSH presente, trailers
`Co-Authored-By` e `Claude-Session`; diff restrito a 6 caminhos (5 A + 1 M), +2.118/−1, modos 100644. Bundle
`57893cf2…..stone63` verificado e **reconstruído em clone separado** (`recon63` = `50dec458…`, mesma árvore); o diff aplica
em F (`git apply --check`). `git status` limpo. Remoto após: `main` = `zenodo-v62` = F, `stone62` = `c262bfc3…`, sem `stone63`.

## 6. Entregáveis
| Arquivo | Bytes | SHA-256 |
|---|---:|---|
| `ADENDO_63-A-C1.md` | 7.285 | `9d55b76ab5e0214d491a53711a1b7c544c43203e4bae15d9dc79ef687708fd80` |
| `RELATORIO_63-L.md` | (este arquivo, fora do ZIP) | — |
| `STONE63L_evidence.zip` (67 arquivos + 17 dirs; manifesto 66/66, sem auto-inclusão) | 1.004.697 | `a9bff54e626668c88b04cf6a64a53c344d9b317fadf3a9f94aff5bfed437f966` |
| `stone63_candidate.bundle` | 30.592 | `d1f7e56fd2846eb1dd627b621779bde8616eb95f31de665b5d9f7106478a5fd7` |
| `stone63_candidate.diff` | 125.863 | `33d876e1bb0b2a1e7e6fb8c5fd8dfb992b038d23f6e886208dd03c6f4885eb7b` |

Bundle, diff e adendo avulsos são byte-idênticos às cópias internas (`cmp`). O ZIP contém adendo, logs brutos (C1, builds
dirigidos 1–6, testes 1–4, rebuild limpo com início/fim/rc, saídas do `ler_63.py`), fontes (fatia inicial, módulos finais,
`lakefile.toml`, controle C1 e `J2Body.lean`), testes, análises (matriz A→L, matriz de testes, mapa de certificados,
avisos ordenados e comparação, assinaturas), ambiente, comandos e scripts, registros Git, hashes da baseline.

## 7. Precisões
- Entre os builds dirigidos só existem os logs e o diff fatia→final; os estados intermediários dos fontes (entre os builds
  2–6) não foram preservados separadamente, pois cada passo foi apenas inserção de `omit`/remoção de hipótese documentada.
- Alcance científico inalterado em relação à 63-A: limite escalar de `c_L(k)` para `k ≥ 1`, regime `0 ≤ β ≤ 1/40000`,
  `|χ| ≤ 1`, espaçamento fixo. Não se afirma estado infinito, limite contínuo, gap, resgate de `HasLatticeMassGap` nem prioridade.

HARD STOP no candidato local. Nenhum push.
