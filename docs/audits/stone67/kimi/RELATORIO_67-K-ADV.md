# RELATÓRIO 67-K-ADV — Auditoria adversarial da Pedra 67

**Fita:** 67-K-ADV — «Até onde se pode esquecer uma borda?» (oito eixos + desafio opcional «a terceira camada»), autorizada integralmente em 2026-12-21.
**Alvo (C):** `b30f4bce1e16bf94736ee27aa0087c5a0901e72a` — único pai S66 = `d0a907e83905381a95f6d43c9916cc1ea24b8d6d` (snapshot zenodo-v66; **não** é o commit auditado 66 `74a4ed73…`).
**Escopo duro:** HARD STOP em C. Sem modificar a árvore rastreada, sem commit, push, PR, CI, tag, Release, depósito, repasse a outro revisor ou Pedra 68.
**Auditor:** Kimi (Moonshot AI), instância de auditoria; acesso anterior nesta linhagem: Pedras 58–66 e erratas 64-C1, 65-C1, 66-C1.
**Registro temporal:** execução em 2026-12-21, entre ~11:30Z e ~12:30Z (UTC; relógio do sandbox em UTC, anotado a partir de `date -u`).
**Limites declarados:** sem toolchain Lean no sandbox — **nenhuma execução Lean foi feita nem inferida**; os laudos apoiam-se em leitura integral dos seis módulos, verificação de custódia, recomputações independentes em Python (geometria e lei do bloco refeitas do zero a partir das definições formais) e aritmética racional certificada para sinais e desigualdades. Provas por `decide`/`simp`/`norm_num` não foram re-executadas; seu conteúdo matemático foi reobtido por rota independente quando usado.

---

## 1. Custódia (completa, limpa)

- Manifesto SHA-256: 44/44 arquivos, cobertura exata verificada por script; CRC `unzip -tq` íntegro; sem symlinks.
- Reconstrução git: `index-pack` de `BASE/base66.pack` (5.269.152 B, SHA-256 `e08a3a76…`), marcador shallow no pai, `bundle verify` OK (caminho absoluto), `bundle unbundle`, checkout destacado em C. `fsck --full` limpo.
- Seis recomputações de árvore em Python (`sha1("tree %d\0"+…)`) coincidem com `git rev-parse` para: raiz S66 `6249764d…`, Phase3 `b047f9fe…`, LatticeGauge `fbede2a2…` (S66) e raiz C `fda7be63…`, Phase3 `46445996…`, LatticeGauge `2bb69f71…` (C).
- Diff `--full-index` byte-idêntico ao entregue (143.742 B, SHA-256 `06fdc687…`); numstat **+2.399/−1**; seis adições `100644` (os seis módulos) + `Phase3/lakefile.toml` modificada; `.github` idêntico (`657f1fd0…` em ambos); `lake-manifest.json` inalterado (SHA-256 `c376bbe9…`, pin Mathlib `9837ca9d…`, inalterado desde a Pedra 58); **146 módulos anteriores intactos**.
- Autor do commit «Claude», 2026-12-21T10:30:50+00:00, Co-Authored-By Claude Fable 5.1; `%G?` = N — **assinatura presente não implica autenticação**; identidade tomada apenas como metadado.
- Cadeia linear de imports: `WilsonCommonShare` (614 linhas) → `WilsonLayerEstimate` (491) → `WilsonBlockComparison` (432) → {`WilsonPinball` (480), `WilsonDLRUniqueness` (220), `WilsonSpatialCovariance` (161)}. Soma das linhas = 2.398 (+1 linha de import no toml) = numstat.
- **Leitura integral:** os seis módulos foram lidos até o último comando (614+491+432+480+220+161 linhas, 100%).

## 2. Contagens e higiene

| Item | Alegado (commit) | Medido | Status |
|---|---|---|---|
| Declarações | 220 (196 teoremas, 12 def, 9 noncomputable def, 3 estruturas) | 196 + 12 + 9 + 3 = **220** | ✅ exato |
| `#print axioms` | um por nome | **220** linhas, cobertura 1:1 por nome (prefixos de namespace conferidos) | ✅ exato |
| Higiene | — | sem `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `set_option`, `native_decide` | ✅ limpo |
| `decide` | — | apenas geometria finita decidível (Pinball l. 79–92; base 66: WilsonBlockLaw l. 533, WilsonIncidentGeometry l. 273) — conteúdo reobtido independentemente (§4, eixos 4 e 6) | ✅ |

## 3. Interfaces da base (65–66) verificadas nos pontos de uso

Assinaturas conferidas textualmente contra a árvore de C (que é byte-idêntica à da 66 auditada nos 146 módulos):

- `KΛ_KΛ_of_subset` (WilsonDLRSpec l. 382): `KΛ e' (KΛ e f) U = KΛ e' f U` com reindexação `j : ι → ι'`, `e' (j i) = e i` — usada em `KΛ_K_mem` com `e := one (e x)`, `j := fun _ => x`, `(fun _ => rfl)`. Direção correta: bloco de fora absorve o de dentro.
- `KΛ_one_eq` (WilsonBlockLaw l. ~520), `one_injective`, `KΛ_one`, `KΛ_nonneg`, `abs_KΛ_le`, `bΛ_pos`, `bΛ_le_one`, `measurable_bΛ` — todas presentes com as assinaturas usadas.
- `integral_ker` (WilsonDLRSpec l. 96), `ker_isProbabilityMeasure`, `measurable_ker`, `measure_inter_eq_lintegral_ker` (l. 283, hipóteses `MeasurableSet[extσ e]` + `MeasurableSet B` — exatamente como o predicado DLR da 67 as quantifica), `extσ_le`.
- `integral_eq_integral_K` (WilsonSingleLinkLaw), `integral_mul_eq_integral_mul_KΛ` (WilsonBlockLaw l. 498: exige `IsLocal r t D`, `∀ l ∈ t, l ∉ range e`, `IsLocal f s C` — usada em `cov_core` com `r := g`, `ht` vindo da disjunção `t ∩ inside r s = ∅`).
- `HasLocalLaw` (LocalInfiniteMeasure l. 56: eventos locais recebem `ofReal (P … A)`), `.isProbabilityMeasure`, `hasLocalLaw_muInf`, `hasLocalLaw_lam_of_code`, `muInf`, `lam`, `Code`.
- `generateFrom_loc` (LocalWindowMarginals l. 177: `generateFrom {A | ∃ s, IsLocalEvent A s} = MeasurableSpace.pi`), `Loc` = `∃ s, IsLocalEvent A s` (LocalMeasureExtension l. 51), `Loc.inter`.
- `K_ind_eq_pK`, `K_ind_update_far` (WilsonSignResponse l. 501: `l ∉ star ℓ` ⇒ kernel inalterado), `pK β d = 1/(1+exp(−βd))` (l. 160), `pK_pos`, `pK_beta_zero`, `d ℓ U = Hloc(U[ℓ:=−1]) − Hloc(U[ℓ:=+1])` (l. 139), `d_eq`, `d_of_Bev_plus`, `Bev`, `Hloc_depends`, `Aev_isLocalEvent`, `isLocal_ind`, `ind_nonneg`, `abs_ind_le_one`, `measurable_ind`.
- `updF_apply_of_not_mem`, `updF_apply_of_injective`, `updF_eq_of_not_mem`, `two_injective`, `regime_sign` (`0 ≤ β → β ≤ 1/40000 → Regime β signChar`), `integrable_of_bound` (medida finita + mensurável + cota), `P_add`, `P_smul`, `P_nonneg`.
- Da própria Pedra 67 (módulo I), usadas pelos demais: `α_pos`, `δ_nonneg`, `α_add_δ`, `q_zero`, `q_nonneg`, `q_lt_one` (β ≤ 1/40000), `q_le_q₀`, `K_eq_αP_add_R`, `R_nonneg`, `R_le`, `abs_R_le`, `isLocal_P_of_subset_insert`, `isLocal_R_of_subset_insert`, `card_N_le`, `card_faceLinks_erase_le`, `self_mem_star`, `mem_N_iff`, `erase_union_star_eq`, `N_eq_nbr`.

Nenhuma divergência de aridade, ordem de argumentos ou hipótese encontrada.

---

## 4. Ataques por eixo

### Eixo 1 — A parte comum (módulo I, WilsonCommonShare) — **PASS NO ESCOPO**

**Alvo:** quebrar a minorização do kernel com distribuição de base assimétrica, massa pontual, grupo não comutativo; normalização por exterior; direção das desigualdades; papel de f ≥ 0; origem do 18; limite β = 0 sem dividir por nulo; localidade do resto.

**Ataques e resultados:**
1. **Massa pontual / base assimétrica:** `μm` é uma medida de probabilidade arbitrária (`variable (μm : Measure G) [IsProbabilityMeasure μm]`); `P e f` integra contra `piLaw μm` (produto). Nenhuma hipótese de não-atomicidade ou densidade em todo o módulo. Com `μm` massa pontual, `K i` vira congelamento determinístico e as cotas `0 ≤ R ≤ δC` seguem valendo (são pontuais nos pesos). Ataque absorvido.
2. **Grupo não comutativo:** as cotas usam apenas `Hloc ∈ [0,12]` (seis faces, `h ≤ 2`, vindo de `|χ| ≤ 1`); nenhum fator é comutado nas provas de `α_P_le_K` (l. 246) e `R_le` (l. 285). Ataque absorvido.
3. **Direção das desigualdades:** `α·P f ≤ K f` exige `bW ≥ α` (pois `bW = e^{−β·Hloc} ≥ e^{−12β}`) e `Z ≤ 1` (regime: `bW ≤ 1` pois `Hloc ≥ 0`); a divisão usa `le_div_iff₀ Z_pos` (l. ~246–260) — `Z > 0` vale para todo β (integrando positivo sobre probabilidade), não apenas no regime. Conferida linha a linha; sem inversão.
4. **Papel de f ≥ 0:** `R_nonneg`/`R_le` exigem `0 ≤ f ≤ C`; a versão com sinal `abs_R_le` (l. 301–315) é obtida pelo deslocamento `f + C` — o mesmo truque cobrado depois em `gap_le_of_abs`. Não há uso indevido de `R ≥ 0` para `f` com sinal.
5. **Origem do 18:** `card_N_le ≤ 18` via `card_faceLinks_erase_le ≤ 3` × 6 faces; o cabeçalho declara honestamente «o valor exato 18 não é reivindicado em geral» (coerente com a errata 66-C1). Recomputação independente: para `two 0` (elo interior em ℤ⁴), **|N i| = 18 exato** (e |star| = 19) — a cota é atingida, logo o orçamento `18δ ≤ q` não tem folga interna. `q = 18δ` por definição (l. 73).
6. **β = 0 sem 0/0:** `K_beta_zero` (l. 237): `aW = bW = 1` em β = 0, `K = P`, sem divisão por quantidade nula (`Z ≥ e^{−12β} > 0` para todo β). `R_beta_zero = 0` (l. 323). `q_zero : q 0 = 0` e `0^r = 0` só invocado com `hr : 1 ≤ r` (`gap_eq_zero_beta_zero`, módulo II l. 440) — a exceção `r = 0` está explícita na hipótese.
7. **Localidade do resto elimina o valor antigo:** `isLocal_R` em `s.erase ℓ ∪ N ℓ` (l. 338): `K ℓ f` lê `star ℓ` apenas através dos **outros** elos (o valor em `ℓ` é o da amostra, não o de `U`); verificado nos levantamentos `isLocal_P_of_subset_insert` / `isLocal_R_of_subset_insert` (l. 356–363) — o valor antigo `U ℓ` realmente desaparece do suporte.

**Passagem bloqueante das objeções:** todas as objeções batem em `bW ∈ [α, 1]` (regime) e na estrutura `K = αP + R` com `R` local em `s.erase ℓ ∪ N ℓ`; sem defeito.

### Eixo 2 — O que o instrumento vê (módulo I + usos) — **PASS NO ESCOPO**

1. **Dois exteriores, elo reamostrado vs. configuração inteira:** `K_i_Vm_eq_Up` (Pinball l. 150: o flip em `k₀ ∉ star i` é invisível para a lei do elo) convive com o controle negativo `ker_whole_config_gap` (módulo I l. 521: exterior copiado distingue configurações inteiras com gap 1) — as duas escalas estão presentes e são consistentes.
2. **Observabilidade do conjunto separador:** `cylD i D` (l. 386) lê só a coordenada `i`; `π i D U = K i 1_{cylD}` (l. 418–448) com `π = α·m(D) + R` — o kernel vê o cilindro pela lei reamostrada, não pelo valor antigo.
3. **σ-álgebra que não distingue todos os pontos:** `extσ e = comap restOut` — eventos exteriores não leem o interior; o predicado DLR da 67 restringe `E` a `MeasurableSet[extσ e]` (módulo V l. 124–127), casando com a hipótese de `measure_inter_eq_lintegral_ker` da 66. Nenhum uso de `E` genérico.
4. **Comentários vs. assinaturas:** «sem cota superior em β» em `first_hit_strict` — assinatura tem só `0 < β` (Pinball l. 161) ✅; `K_i_Vm_eq_Up` exige `0 ≤ β ≤ 1/40000` completos (l. 150) ✅; «o valor 18 exato não é reivindicado» (I, l. 142–154) ✅.
5. **Soma de influência refeita:** `c i j = δ·[j ∈ N i]` (l. 465), `c_diag = 0`, `sum_c_le ≤ q` sobre qualquer `T` finito; na geometria do pinball a soma vale **18δ = q** exato (|N i| = 18 medido independentemente). `abs_π_sub_le ≤ δ` **sem fator 2** (l. 453) — conferido: a cota vem de `|R| ≤ δ` para indicadoras (`abs_R_le` com `C = 1`), sem perda.

### Eixo 3 — Quantificadores e indução (módulo II, WilsonLayerEstimate) — **PASS NO ESCOPO**

1. **Ordem dos quantificadores em `Pair.step` (l. 198–204):** `∀ i ∈ A, ∀ f (local, ≥ 0)`, depois a disjunção — e o valor congelado `g` é **comum aos dois funcionais** (pode depender de `i` e de `f`). O ataque «duas escolhas incompatíveis de congelamento» é bloqueado pela própria estrutura; a instanciação concreta `pair_directed` (módulo III l. 255–268) fornece `g = U i = V i`, igual para os dois lados, usando `KΛ_frozen` em cada bloco.
2. **Uso oculto de `i ∉ t` no passo `insert i t`:** não há — o ramo de congelamento trata `l = i` por `Function.update_self` nos dois lados (l. 305–306); o cabeçalho declara «`i ∈ t` é permitido» e a prova sustenta.
3. **Sobreposição / retorno de vizinho processado na indução interna:** `b ∪ N i` pode conter elos já processados; a contagem `|b ∪ N i| ≤ |b| + 18` via `card_union_le` é exata para Finset (união idempotente), e o excesso é absorvido por `cap_weaken` (orçamento maior). Nenhuma independência, nenhuma árvore de caminhos.
4. **Orçamento refeito sem hipóteses:** `(1−δ)·z(qa+b) + δ·z(qa+b+18) = z(qa+b) + 18δz ≤ z(q(a+1)+b)` ⟺ `18δ ≤ q` (budget, l. 333–338) — identidade exata, folga nula; a constante 18 entra uma única vez por elo processado.
5. **Ativação completa:** varri `cap_layers` (l. 342–387): os passos usam `i ∈ s ⊆ inside (n+1) s` e as chamadas internas usam `inside n b ⊆ inside n (grow s)` por monotonia; a união das regiões exigidas é exatamente `s ∪ inside n (grow s) = inside (n+1) s` — **a hipótese é a conta justa**, sem camada cobrada a menos (eixo 4 abaixo confirma a equivalência com o halo).
6. **`Lin` (l. 156–161):** campos com domínios separados (`const` todo c; `nonneg`/`add` com mensurabilidade e cotas explícitas; `smul` sem condições — vale para integrais por `integral_mul_left`, incondicional em Mathlib). `Lin.le` (l. 169–179) usa `nonneg` de `C − f` com as cotas certas. `Lin.of_measure` (l. 183) exige probabilidade — ponto de carga para o eixo 7.

### Eixo 4 — Significado das camadas (módulos II–III, geometria) — **PASS NO ESCOPO**

1. **Primeiras regiões ativas recomputadas do zero** (implementação própria das definições formais em Python): `inside 1 {i} = {i}`, `inside 2 {i} = star i` (= `inside_two_singleton_i`, Pinball l. 382), `inside 3 {i} = grow (star i)` com **123 elos** medidos — usado no desafio opcional (§5).
2. **Suporte vazio:** `inside r ∅ = ∅` por indução; hipótese de ativação vazia; `Cap ∅ 0` coerente com `cap_base` (funcional constante em suporte vazio via `Lin.const`). `r = 0` dá só a cota trivial `|s|` — honesto.
3. **Crescimento com coordenadas negativas / borda exata da caixa:** `star_near` (l. 328–353) prova deslocamento ≤ 1 por coordenada; minha recomputação mostra que **±1 é atingido** (faces em `z − e j`), logo o crescimento de caixa `d → d+1` por camada (`inBox_grow`, `inBox_halo`, l. 357–381) é justo, não folgado. O cabeçalho declara «cobrir a caixa é suficiente, não ótimo» ✅.
4. **Plaqueta vista por trás / dobra:** `pairFaces` inclui as duas faces (`z` e `z − e j`) com `min/max` de direções; recomputei `incident (two 0)` e `incident (two 1)` a partir de `faceLinks`/`pairFaces` e obtive **exatamente** as listas decididas em `incident_i_eq`/`incident_j_eq` (Pinball l. 86–92).
5. **Origem, extremidade, incidência, métrica euclidiana, torus:** distinção mantida — a métrica é incidência em plaquetas (gráfica), o transporte para caixas de ℤ⁴ é um corolário declarado, e o módulo III afirma explicitamente que esta caixa **não** é o limiar da 66 no toro (l. 36–37, 312–313). Nenhuma conclusão além do escopo.

### Eixo 5 — O exterior não desenhado (módulo III, WilsonBlockComparison) — **PASS NO ESCOPO**

1. **Ordem de composição da absorção:** `KΛ_K_mem` (l. 143–148) = bloco primeiro, elo depois, via `KΛ_KΛ_of_subset` com reindexação explícita. **Verificação numérica independente do zero** (pesos do bloco refeitos das faces e da lei de referência): `KΛ two (K i f) U = KΛ two f U` com igualdade exata em ponto flutuante e inteiro em β = 0,01 e β = 1/40000 (f = 1_{A i}).
2. **Blocos não encaixados, enumerações distintas:** D2 quantifica `ι, ι'` Fintypes arbitrários, só injetividade; a ativação é `range e ∩ range e'` — nenhuma compatibilidade de enumeração é usada (a absorção é por elo, `fixed_KΛ` l. 151–156). Ataque absorvido.
3. **Elo desenhado por um único bloco:** corretamente **excluído** de `directed` (l. 251–252 exige ambos os ranges, ou fora de ambos com `U i = V i`). **Contraexemplo explícito à extensão ingênua** (contar como ativo todo elo onde os exteriores coincidem, mesmo dentro de um único bloco): `G = ℤˣ`, `Φ = KΛ (one i) U`, `f = 1_{A i}`, `U = V` qualquer com `U i = V i`; o ramo de congelamento daria `Φ g' = f(U[i:=g]) = [g = 1]`, mas `Φ f = pK β 12 = 1/(1+e^{−12β}) ∉ {0,1}` para β > 0 — logo `Φ g' ≠ Φ f` para todo `g` fixo, e o passo `cap_step` quebraria. A restrição do candidato é **necessária**, não defeito.
4. **Hipótese apenas suficiente:** `inside_subset_of_box` (l. 389–392) declarada «suficiente, não ótima»; `gap_block_of_subset` (bloco contendo `inside r s`) convive com D3 mais fraco — marcado como tal.

### Eixo 6 — O fliperama (módulo IV, WilsonPinball) — **PASS NO ESCOPO**

**Recomputação independente exigida pela fita (do zero, faces + lei de referência, não as marginais do texto):**

- `FΛ two = incident i ∪ incident j` tem **11 faces** (1 compartilhada, contada uma vez — Finset). Faces compartilhadas medidas: `|incident i ∩ incident j| = 1` (`((0,0,0,0),(0,1))`), `|incident j ∩ incident k₀| = 1` (`((0,0,0,0),(1,2))`), `|incident i ∩ incident k₀| = 0` — exatamente o que os campos 12/8/12/8 e 8/4 codificam.
- Pesos `w(σ;U) = exp(−β·HΛ(updF two U σ))`, `σ` na ordem `(+,+),(+,−),(−,+),(−,−)`:
  - `HΛ(Up) = (0, 12, 12, 20)` → `w(Up) = (1, e^{−12β}, e^{−12β}, e^{−20β})`;
  - `HΛ(Vm) = (2, 10, 14, 18)` → `w(Vm) = (e^{−2β}, e^{−10β}, e^{−14β}, e^{−18β})`.
- Marginais normalizadas `P(σ₀=+1)`: coincidem com as **quatro equações de absorção** do candidato (`p = b+(a−b)v`, `v = b+(a−b)p`, `p' = b+(a−b)v'`, `v' = c+(b−c)p'`, com `a = pK β 12`, `b = pK β 8`, `c = pK β 4`) com erro ≤ 1,1e−16 (flutuante) em β = 0,01; 1/40000; 1e−6; 2,5e−9, e com as formas fechadas `p = b/(1−a+b)`, `p' = (b+(a−b)c)/(1−(a−b)(b−c))`.
- **Sinal isolado sem ponto flutuante:** `p − p' = (a−b)·[(b−c)(1−p') + (a−b)p]`; cada fator com cota racional certificada (intervalos de Taylor alternante para `e^{−x}`, Frações exatas): em β = 1/40000, `p − p' ∈ [6,250000e−10, 6,250000e−10]` > 0, e `≤ q²` com `q² ≥ 2,9151253531e−05` (certificado; ratio limite 1/46656). Caso zero: `p = p' = 1/2` (β = 0) ✅.
- **Regimes confrontados:** primeiro impacto sem cota superior em β (monotonia de `pK` no campo); segundo impacto exige Regime (álgebra `KΛ`). D2 só alcança `r = 1` (`star i ⊄ range two`, testemunha `((1,0,0,0),1)`), D3 alcança `r = 2` (`k₀ ∉ star i`) — ambos os pontos reobtidos por conta própria.
- **Leituras indevidas bloqueadas:** o cabeçalho (l. 36–40) nega explicitamente trajetória, tempo, correlação espontânea e massa infinita — o conteúdo formal não as contém.

### Eixo 7 — Circularidade do alvo central (módulo V, WilsonDLRUniqueness) — **PASS NO ESCOPO**

1. **Duas probabilidades rivais, mesma especificação:** E1 (`FixedOne.unique`, l. 107–116) e E2 (`DLR.unique`, l. 171–173) não assumem `HasLocalLaw` de nenhum dos lados, nem terceira medida, nem `Code`/`StandardBorelSpace` — conferido nos termos de prova: apenas `Pair.of_fixed`, `gap_le_of_abs`, `q^r → 0` e π-sistema. O kernel `ker` entra como parte da **especificação** (igual para as duas rivais), não como conclusão — sem circularidade.
2. **Cada seta DLR auditada:** `bind_eq` (E = univ, l. 136–142) → `integral_KΛ` (l. 145–161, via `lintegral_bind` + `integral_ker`, massa total preservada porque `ker` é núcleo de probabilidade) → `fixedOne` (bloco unitário, l. 164–168) → `unique`. Nenhuma premissa contém `μ = ν`.
3. **Limite com suporte fixo:** `FixedOne.integral_eq` fixa `s` e manda `r → ∞` — o fator `|s|` não cresce; `q < 1` vem de `q_lt_one hR.hsmall`. Exatamente o ponto onde um argumento frouxo deixaria `|s|` crescer; aqui não cresce.
4. **Geração da σ-álgebra:** `generateFrom_loc` + `Loc.inter` verificadas (eventos locais = π-sistema gerando `MeasurableSpace.pi`); acordo em `univ` por probabilidade.
5. **Remover a condição de probabilidade:** a medida nula satisfaz `∫ K i f dμ = ∫ f dμ` (0 = 0), mas falha `IsProbabilityMeasure` — e sem ela `Lin.const` quebra (`Lin.of_measure`) e o passo `μ univ = ν univ` do `ext_of_generate_finite` colapsa. A hipótese é **carregante**; o candidato a inclui. ✅
6. **Existência examinada à parte:** E3 (l. 177–187) marcada «só agora», duas rotas **suficientes** (`muInf` Borel; `lam` com `Code` explícito), sem reivindicar necessidade. `DLR.hasLocalLaw`/`FixedOne.hasLocalLaw` como corolários sob Borel. Escopo honesto (l. 35–40).

### Eixo 8 — Separação espacial (módulo VI, WilsonSpatialCovariance) — **PASS NO ESCOPO**

1. **Escolha do bloco e lugar do segundo observável:** `cov_core` usa `e = blockOf (inside r s)`; `g` vive em `t` disjunto de `inside r s`, e `ht : ∀ l ∈ t, l ∉ range e` sai por `range_blockOf`. É exatamente a condição de `integral_mul_eq_integral_mul_KΛ` da 66 — conferida na assinatura.
2. **Subtração da média e integrabilidade:** `m = ∫ f dμ` constante; `∫ g·KΛ f − m·∫ g = ∫ g·(KΛ f − m)` via `integral_mul_right` + `integral_sub` com integrabilidade certificada por `integrable_of_bound` (cotas `D·C` e `D·|m|`); probabilidade vem de `hμ.isProbabilityMeasure`.
3. **Hipótese de lei local rastreada em todos os passos, inclusive indiretos:** três usos — (a) probabilidade, (b) `fixed_hasLocalLaw` → `Fixed` → `Pair` (F0), (c) `integral_mul_eq_integral_mul_KΛ` (a «segunda entrada»). Nenhum uso oculto além desses; o cabeçalho (l. 15–16, 28–33) diz exatamente isso.
4. **Provocação de sinal com teste com sinal:** fator `2C` em `cov_le_of_abs` vem do deslocamento `f + C` (constantes cancelam via `Lin.add_const`) — consistente; `cov_le_of_nonneg` fica com `C` para `0 ≤ f ≤ C`.
5. **Independência indevida em r = 0:** `inside 0 s = ∅`, disjunção vazia, cota `2CD|s|` — o diâmetro trivial (válido sempre; para `s = ∅` a covariância é 0 por `f` constante). Nenhuma independência reivindicada.
6. **Comentários vs. hipóteses efetivas / uniformidade:** o enunciado F corresponde às assinaturas; a cota não depende de `|t|` nem do exterior `U` (pontual em `U` via F0) — o que permanece uniforme quando o suporte cresce está claro. `cov_ind_le` usa a probabilidade de novo (fator 1, eventos). Em β = 0: `q = 0` ⇒ covariância 0 para `r ≥ 1`, coerente com medida produto.

---

## 5. Desafio opcional — «a terceira camada» — **REFUTADO (nos dois braços)**

A fita pede: trocar o teto `q(β)²` por `q(β)³` para todo β > 0 no regime, sem trocar `q(β)` pelo majorante uniforme `q₀`. **Ausência de hipótese não bastaria para refutar — aqui há contraexemplo explícito certificado e inclusão inválida, então a refutação é legítima.** Não condiciona a aprovação; C inalterado.

**Braço 1 — a inclusão necessária para aplicar o método em r = 3 é inválida (neste exemplo).**
Recomputação independente: `inside 3 {i} = grow (star i)` (123 elos) e **`k₀ ∈ inside 3 {i}`** (pois `k₀ ∈ N j`, `j ∈ star i`), enquanto `k₀ ∉ directed two two Up Vm` (fora dos dois blocos e `Up k₀ ≠ Vm k₀`). Logo a hipótese de `gap_directed_ind` falha em `r = 3`: o método **não pode ser invocado** na terceira camada deste exemplo — a fronteira da segunda camada é exatamente onde a perturbação mora.

**Braço 2 — o teto numérico mais forte é falso.**
Com `p, p'` as marginais do bloco acima e `q(β) = 18(1 − e^{−12β})`:

- **Limite justificado** (séries exatas): `p − p' ~ β²`, `q(β)² ~ (216β)²`, `q(β)³ ~ (216β)³`; logo `(p−p')/q² → 1/46656` (o teto da 67 tem a **escala certa** em β) e **`(p−p')/q³ → ∞`** quando `β → 0⁺`.
- **Contraexemplo certificado (aritmética racional exata, intervalos de Taylor alternante, sem ponto flutuante):** em `β = 1/400000000` (dentro do regime `0 < β ≤ 1/40000`):
  `p − p' ≥ 6,250000e−18` (Fração exata, ver reprodução abaixo) **>** `q(β)³ ≤ (216β)³ = 1,574640e−19` — violação por fator **≈ 39,7**.
- Controle do teto original: `p − p' ≤ q²` certificado em β = 1/40000; 1/400000; 1/1e7; 1/1e9 (margens largas).

**Leitura estrutural:** a resposta do fliperama é genuinamente de **segunda ordem** em β (dois impactos, dois fatores de influência `δ ~ 12β`), portanto `q²` é a taxa correta e `q³` decai rápido demais perto de β = 0. A inclusão `k₀ ∈ inside 3 {i}` mostra também que a geometria não permite a terceira passada sem engolir a fronteira perturbada. O desafio **não** indica defeito no candidato — que nunca reivindica `q³`.

**Reprodução (resumo):** `pK β d = 1/(1+e^{−βd})`; `a,b,c = pK β {12,8,4}`; `p = b/(1−a+b)`; `p' = (b+(a−b)c)/(1−(a−b)(b−c))`; `p − p' = (a−b)[(b−c)(1−p')+(a−b)p]`; cotas racionais `L ≤ e^{−x} ≤ U` por Taylor alternante em `Fraction`; `q³ ≤ (18·12β)³` por `1 − e^{−x} ≤ x`.

---

## 6. Tabela de tentativas (síntese)

| # | Eixo | Tentativa | Resultado | Bloqueio |
|---|---|---|---|---|
| 1 | 1 | massa pontual / base assimétrica | sem efeito | cotas pontuais nos pesos; sem não-atomicidade |
| 2 | 1 | grupo não comutativo | sem efeito | só `\|χ\| ≤ 1`; nenhum fator comutado |
| 3 | 1 | inverter desigualdades α·P ≤ K | falha | `bW ≥ α`, `Z ≤ 1`, `le_div_iff₀ Z_pos` |
| 4 | 1 | β = 0 com 0/0 | falha | `K = P` em β = 0; `Z ≥ e^{−12β} > 0` ∀β |
| 5 | 2 | exterior copiado vs. elo reamostrado | coexistem | `K_i_Vm_eq_Up` + `ker_whole_config_gap` |
| 6 | 2 | σ-álgebra cega a pontos | tratada | `E ∈ MeasurableSet[extσ e]` |
| 7 | 3 | duas escolhas de congelamento | bloqueada | `g` comum em `Pair.step`; `g = U i = V i` em D3 |
| 8 | 3 | `i ∈ t` escondido / retorno de vizinho | absorvido | `update_self` nos dois lados; contagem Finset exata |
| 9 | 3 | constante perdida no orçamento | não há | identidade exata com `18δ ≤ q` |
| 10 | 4 | cobrar camadas a menos | não ocorre | `inside (r+1) s = halo r s` exato; ativação = conta justa |
| 11 | 4 | borda da caixa / coordenadas negativas | justo | `star_near` atinge ±1 (recomputado) |
| 12 | 5 | blocos não encaixados, enumerações distintas | absorvido | absorção por elo; ranges arbitrários |
| 13 | 5 | extensão ingênua do `directed` | quebra (contraexemplo explícito, §4.5.3) | congelamento falha no lado do bloco: `[g=1] ≠ pK β 12` |
| 14 | 6 | refazer pesos do bloco do zero | coincide | `HΛ(Up)=(0,12,12,20)`, `HΛ(Vm)=(2,10,14,18)`; 4 equações exatas |
| 15 | 6 | sinal por ponto flutuante | evitado | intervalos racionais certificados |
| 16 | 7 | premissa circular nas setas DLR | não achada | kernel = especificação comum; E1/E2 sem lei local |
| 17 | 7 | remover condição de probabilidade | quebra unicidade | medida nula é contraexemplo; hipótese carregante |
| 18 | 8 | independência indevida em r = 0 / sinal | sem defeito | cota trivial em r = 0; fator 2C pelo deslocamento |
| 19 | opc. | `q³` no lugar de `q²` | **refutado** | inclusão r = 3 inválida + contraexemplo certificado fator ≈ 40 |

## 7. Veredito

- **Eixos 1–8: PASS NO ESCOPO** (oito de oito).
- **Desafio opcional: respondido — refutado nos dois braços** (inclusão r = 3 inválida no exemplo; teto `q³` falso com contraexemplo certificado), sem alterar C.
- **Veredito global: PASS NO ESCOPO** sobre C = `b30f4bce1e16bf94736ee27aa0087c5a0901e72a`, dentro dos limites de verificação declarados (§8).

## 8. Distinções e limites de verificação

**Distinções pedidas pela fita:**
- **Defeito:** nenhum encontrado.
- **Imprecisão de linguagem:** nenhuma que altere o conteúdo — os avisos («18 exato não reivindicado», «caixa suficiente, não ótima», «sem trajetória/correlação espontânea», «rotas suficientes, não necessárias») estão alinhados com os teoremas.
- **Hipótese suficiente:** cobertura da caixa (III), bloco contendo `inside r s` (D2/D3), existência via Borel ou `Code` (E3) — todas marcadas como suficientes.
- **Conclusão além do escopo:** nenhuma; os cabeçalhos negam explicitamente taxa ótima, gap espectral, contínuo, evolução temporal e qualquer afirmação fora do regime `0 ≤ β ≤ 1/40000`.
- **Correção mínima necessária:** nenhuma.

**Limites:**
1. **Sem execução Lean.** Nada foi inferido da presença de `#print axioms`, `decide`, `simp` ou `norm_num` além da leitura; o conteúdo geométrico e aritmético usado foi reobtido por rotas independentes (implementação própria das definições; aritmética racional certificada). Não verifico o kernel Lean nem a ausência de axiomas além dos usuais.
2. A conferência de interfaces com a base 65–66 é **textual** (assinatura + ponto de uso), não compilada.
3. As recomputações em ponto flutuante serviram apenas de cruzamento; todo sinal e toda desigualdade decisivos (p − p' > 0, p − p' ≤ q², refutação de q³) foram isolados com **Frações exatas e intervalos certificados**.
4. A identidade do autor do commit é metadado não autenticado (`%G?` = N); julguei o conteúdo, não a procedência desejada.
5. Este parecer cobre exclusivamente C conforme a fita 67-K-ADV; **não** executo Pedra 68, não repasso a outro revisor, não altero a árvore rastreada.

## 9. Separação entre resultados do candidato e conclusões próprias

- **Do candidato (conferidos e endossados dentro dos limites):** a estrutura `K = αP + R` com `0 ≤ R ≤ δC`; a influência `c i j = δ[j ∈ N i]` com soma `≤ q`; a estimativa em camadas `Cap s (q^r |s|)` sob `inside r s ⊆ A`; a absorção `KΛ_K_mem`; D2/D3 com os tetos `C|s|q^r` / `2C|s|q^r`; o fliperama com os quatro campos e as quatro equações de absorção; unicidade DLR/`FixedOne` sem lei local nem terceira medida; covariância `≤ 2CD|s|q^r`.
- **Próprias (auditor):** recomputação da geometria (`incident`, `star`, `inside`, 11 faces de `FΛ two`, faces compartilhadas 1/1/0, `inside 3 {i}` com 123 elos e `k₀` dentro); recomputação dos pesos do bloco e das marginais do zero; contraexemplo à extensão ingênua do `directed`; certificação racional de `0 < p − p' ≤ q²`; e a **refutação do desafio `q³`** (limite justificado + contraexemplo certificado em β = 1/400000000).

---

**HARD STOP em C.**
