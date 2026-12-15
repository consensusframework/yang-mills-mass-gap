# RELATORIO 63-K-ADV — Revisão adversarial da Pedra 63

**Candidato:** `50dec45890f977c4d75d85f750292b76a330d63c` ("Stone 63: comparison of a square correlation across volumes and its limit (five modules)")
**Base:** `57893cf2d46ef7b8c58b569c0cdc87171638f3fa` (zenodo-v62), reconstruída por `index-pack` sobre `BASE/base62.pack`
**Fita:** `00_FITA_63-K-ADV.md` (pacote `PEDRA63_PARA_KIMI.zip`, SHA-256 `f08fc2fcc8ab89493947830379a6bde985c890e099790e64c6c29aed36c8980d`)
**Alvo especial da fita:** derrubar a passagem ao limite (pergunta 5)
**Data da revisão:** 2026-12-16. Carimbos temporais desta revisão em **UTC+8** (horário do sandbox).
**Modo:** leitura adversarial integral; **sem execução Lean nesta revisão** (sem toolchain no sandbox; toda verificação de tipos/instâncias é leitura de papel sobre o texto-fonte). Nenhuma alteração ao candidato, nenhuma publicação, nenhuma integração.

---

## 1. Custódia (resumo executivo — todos os checks passaram)

1. Manifesto do pacote: todos os hashes OK; árvores F `4ab5fa9350c2d76fbc474f34cf8656d534787e78` (base) e C `c29c4925fffe4997ee0d1808536d7771f4f21958` (candidato) conferem com `CUSTODIA.md`.
2. `git bundle verify`: OK; pai único = base; `diff` byte-idêntico ao anunciado (+2118/−1, seis caminhos: cinco módulos novos + um hunk de uma linha no lakefile acrescentando exatamente os cinco nomes).
3. `git fsck` limpo; recomputação independente dos objetos tree (basenames, modos normalizados) bate com `git rev-parse` em todos os níveis: LatticeGauge `0029b3a1…`, Phase3 `f39cd2bf…`, raiz base `4ab5fa93…`, raiz candidato `c29c4925…`.
4. `ARQUIVOS.tsv`: blobs e SHA-256 dos cinco módulos conferem; FONTES == checkout == TEXTO, byte a byte, para os cinco módulos (reconferido nesta sessão por `cmp`).
5. Commit assinado (SSH ed25519, assinatura presente, não verificada — nível L3, como nas pedras anteriores); autor "Claude <noreply@anthropic.com>", 1797352237 = 2026-12-15T16:30:37Z; mensagem descreve fielmente os cinco módulos e as cotas.
6. `lake-manifest.json` inalterado desde a Pedra 58 (SHA-256 `c376bbe9…`); toolchain `leanprover/lean4:v4.15.0`, Mathlib pin `9837ca9d…`.

## 2. Alcance real de leitura

**Leitura integral, linha a linha, na ordem da prova:**

| Módulo | Linhas | Lido |
|---|---|---|
| ActivityWindowTransport.lean | 844 | 1–844 (integral) |
| SquareWindowSeparation.lean | 302 | 1–302 (integral) |
| SquareWindowComparison.lean | 267 | 1–267 (integral) |
| SquareCorrelationComparison.lean | 539 | 1–539 (integral) |
| SquareCorrelationLimit.lean | 165 | 1–165 (integral) |

**Interfaces da base verificadas nos pontos exatos de uso** (checkout completo da base reconstruída, não apenas os extratos TEXTO):

- `abs_gibbsExpectation_sub_activityRestrictedExpectation_le_local_exp_decay` (ActivityRestrictionStability.lean l.61–79): enunciado exato `|G(f) − A(f,s,r)| ≤ 2·Cf·exp(8·card(supportLinkFinset s)/113)·exp(−n/2)`, hipóteses `0≤β`, `Measurable χ`, `|χ|≤1`, `β≤1/40000`, `DependsOnlyOn`, `Measurable f`, `0≤Cf`, `|f|≤Cf`, `WalkBarrierSeparated s r n`. Aplicações dos módulos III e IV conferidas argumento a argumento.
- `gibbsExpectation_translate` (Translation.lean l.104–107): invariância da expectativa de Gibbs **plena** por translação, **sem hipóteses adicionais** além das de sempre — vale para todo β, não só no regime pequeno. Ponto decisivo para o recentramento (eixo 3).
- `truncatedCorrelation` (Translation.lean l.132–135): `E[f·g] − E[f]·E[g]`, na ordem usada por `c`.
- `abs_wilsonLoopExpectation_le_one` (WilsonExpectation.lean l.64–69): hipóteses `Measurable χ`, `0≤β`, `|χ|≤1` — **sem** `hsmall`. Confere com o uso em `abs_u_le_one` (módulo IV l.244–246).
- `abs_truncatedCorrelation_sqLoop_le_uniform` (ShiftedSquareSeparation.lean l.414–421), `sqShift` (l.86: `(shift · dir2)^[k] x`), `sqLoop` (l.89), `dir0/dir1` (l.72–73: `⟨0,·⟩`, `⟨1,·⟩`), `wilsonLoop_sqLoop_translate_iterate` (l.153–156): cadeia defeq da herança v62 verificada elo a elo (eixo 5).
- `WalkBarrierSeparated` (WalkSeparation.lean l.49–53): convenção `n ≤ w.length + 1` — casa com a produção do módulo II (eixo 2).
- `activityRestrictedExpectation = markedGas / polymerGas` (ActivityRestrictedObservableGas.lean l.135–139); `activityRestrictedMarkedGas_one_empty` (l.147–151); `activityRestrictedPolymerGas_pos` (l.167, positividade sob o regime pequeno — lema da base, usado onde a razão é **consumida**, não onde é **transportada**).
- `regionAllowed` (l.53: `¬ typedTouchesSupport η r`), `regionAllowedFamilies`/`mem_regionAllowedFamilies` (l.92–101: `TypedCompatible Γ ∧ ∀ η ∈ Γ, regionAllowed r η`); `typedTouchesSupport η s = blockTouchesSupport η.val s` (RestrictedGas.lean l.54–56); `blockTouchesSupport C s = ¬ Disjoint (blockLinkSupport C) s` (ObservableBlockFactorization.lean l.58–61); `blockLinkSupport` (PlaquetteConnectivity.lean l.182–186); `PlaquetteCompatible = Disjoint` dos suportes (PolymerGeometry.lean l.60–62); `IsPlaquettePolymer = Nonempty ∧ admissible ∧ IntrinsicallyConnected` (l.54–58); `Polymer N` como subtipo do universo (KPCoefficients.lean l.68); `rawFamily = image Subtype.val` (KPTypedGas.lean l.57–59); `markedRawFamilyWeight` (ObservableGas.lean l.85–93: integral conjunta nos que tocam × produto de pesos nos remotos); `polymerWeight_eq_integral` (l.72–76 via `gibbsExpectation_zero`, Beta0.lean l.40–43).
- `localPlaquetteAction = 1 − χ(plaq)` e `plaquetteActivity = exp(−β·action) − 1` (PlaquetteActivity.lean l.43–53): com `|χ| ≤ 1` e `β ≥ 0`, atividade em `[e^{−2β}−1, 0]` — **limitada**; todos os integrandos do transporte são limitados em espaço de probabilidade, logo genuinamente integráveis (as igualdades de integrais de Bochner do módulo I são entre quantidades finitas, não `0 = 0` por não-integrabilidade).
- `translate d U = fun ℓ => U (shift ℓ.1 d, ℓ.2)` (Translation.lean l.44–45): direção coerente com `wilsonLoop_sqLoop_translate_iterate`.
- `supportLinkFinset`, `mem_supportLinkFinset` (CovarianceCoreLocalBudget.lean l.46–56), `supportLinkFinset_union_card_le` (CovarianceDecay.lean l.32–35).
- `admissiblePlaquettes` (filtro `μ.val < ν.val`), `plaqLinkSet`, `plaquetteGraph` (inclui degeneradas e invertidas) — já auditados na Pedra 62, reconferidos nos pontos de uso.

**Higiene:** os cinco módulos não contêm `sorry`, `native_decide`, `set_option`, `axiom` ou `admit` (a única ocorrência do padrão é a própria declaração de higiene no cabeçalho). Imports: exatamente a cadeia esperada (Mathlib + módulos da base + módulos anteriores da cadeia 63), nenhum import estranho. Os blocos `#print axioms` existem nos cinco arquivos; sua **saída** não é verificável sem execução Lean — registrado como confiança de compilação (§8).

## 3. Veredito global

**PASS NO ESCOPO.**

Nenhuma das seis frentes de ataque da fita produziu defeito. A passagem ao limite (alvo especial) sobrevive ao assalto dedicado: a prova de Cauchy é por módulo explícito (sem "limitada ⟹ converge", sem monotonicidade, sem medida infinita), a disciplina de quantificadores é legítima, o domínio de `cinf` é `k ≥ 1` com unicidade, o erro a volume finito é herdado por `le_of_tendsto` com lado direito independente de `N`, e a herança da cota v62 é por igualdade definicional verificada elo a elo. O escopo reivindicado é exatamente o que os tipos sustentam — nem um milímetro a mais.

Vereditos por eixo: E1 (transporte) **PASS**; E2 (profundidade) **PASS**; E3 (o que é medido) **PASS**; E4 (constantes) **PASS**; E5 (limite) **PASS**; E6 (escopo) **PASS**.

Detalhes, tentativas concretas e pontos decisivos em §§4–9; observações sem impacto em §10; limites desta revisão em §11.

---

## 4. Eixo 1 — o transporte na janela comum (pergunta 1 da fita)

**Tese atacada:** `activityRestrictedExpectation_transport` (módulo I l.764–773) — os funcionais restritos de dois toros `M ≤ N` coincidem quando a marca concorda na janela comum, **sem** inclusão de um toro no outro: só a janela é identificada.

**Arquitetura verificada:** A.0 transporte integral abstrato via `extend` (l.63: valor fora da imagem = 1, inversão por `Classical.choose` + injetividade) e `integral_eq_integral_window` (l.83–137, fatoração do espaço produto pelo predicado da imagem via `piEquivPiSubtypeProd` + `Equiv.ofInjective`); A.1 casts `Fin.castLE` com disciplina de costura (`castSite_shift`, l.206, **exige `NoWrap`** — deslocamento e cast só comutam longe da costura); A.2 `faces W` (plaquetas admissíveis com as quatro origens de elos em `W`) e `subset_faces_iff_support` (l.246); A.3 polímeros sobem e descem (`liftPoly`/`lowerPoly`, l.474/480) com idas-e-voltas (`lowerPoly_liftPoly` l.509, `liftPoly_lowerPoly` l.523); A.4 pesos e o quociente.

**Ataques concretos e pontos decisivos:**

1. **Plaquetas espúrias na costura (faces sem pré-imagem).** Tentei construir uma plaqueta admissível de `N` com suporte em `WN h W` que não fosse imagem de plaqueta de `M` — o candidato a contraexemplo mora numa plaqueta que "usa" a costura de `N` sem análogo em `M`. Morre em `faces_WN_eq_image` (l.284–338): o pullback pelo primeiro elo `(y,μ)` obtém `y = castSite h x` com `(x,μ) ∈ W`; `Good W` (l.268: toda origem da janela é `NoWrap`) força, via `castSite_shift`, que os demais vértices também sejam casts. Hipótese decisiva: `Good` — sem ela o pullback falha exatamente na costura, e o candidato **nunca** a descarta (verificado em todos os usos: módulo III l.52–55 `good_boxW`, exigindo `B+2 ≤ M`).
2. **Perda de multiplicidade.** As imagens são por `castPlaq`, injetivo (l.187); `rawFamily` é imagem por `Subtype.val`, injetiva; a bijeção de famílias é por `Finset.sum_nbij'` (l.748–752) com o par inverso `lowerFam_liftFam` (l.589–596) / `liftFam_lowerFam` (l.598–605) — exigidos **dentro** das famílias permitidas, onde o ramo de fallback `defaultPolymer` é inalcançável (`val_subset_faces_of_allowed`, l.444). Sem colisões, sem perdas.
3. **Famílias sem pré-imagem / direção do transporte.** Toda família permitida de `N` é imagem da sua `lowerFam` (ida-e-volta à direita), e a igualdade final é `funcional_N (cast '' s) (r (WN h W)) = funcional_M s (r W)` (l.769–770) — direção grande = pequeno, consumida coerentemente nos módulos III/IV (`hAeq : AN = AM`, III l.229, IV l.410).
4. **Numerador E denominador.** A razão é reescrita pelos dois teoremas separados: `activityRestrictedMarkedGas_transport` (l.739–752, numerador marcado — a parte difícil: partição toca/não-toca transportada por `blockTouchesSupport_image`, l.687–692, e pesos por `polymerWeight_image`, l.671–676) e `activityRestrictedPolymerGas_transport` (l.754–760, denominador via `activityRestrictedMarkedGas_one_empty`). A igualdade de razões por reescrita não precisa de não-nulidade; onde a razão é **consumida** (lema v61), a positividade do denominador é lema da base (`activityRestrictedPolymerGas_pos`) sob as mesmas hipóteses de regime. Verificado.
5. **Janela vazia, M = N, faces a "+1 passo".** `W = ∅`: `Good` vacuoso, `faces ∅ = ∅`, e `AgreeOnWindow` vacuoso só admite marcas constantes iguais — conteúdo trivial, nada explorável. `M = N`: casts são a identidade, transporte reflexivo. Plaquetas "um passo além" da caixa (origem na fronteira, vizinho fora) **não** são faces (o suporte exige as quatro origens dentro) e são exatamente a zona rasa do potencial de profundidade do módulo II — coerente.
6. **Mensurabilidade, normalização, integrabilidade.** `measurable_extend` (l.75), `measurable_blockActivity` (l.665–669); as integrais são de Bochner sobre `Measure.pi` de probabilidades com integrandos limitados (atividade em `[e^{−2β}−1, 0]` no regime) — integráveis de verdade; as igualdades de A.0 não são `0 = 0` por não-integrabilidade. `agree_iff` (l.632–636) converte a hipótese pontual de A.0 para `AgreeOnWindow` sem perda.

**Veredito do eixo: PASS.** O transporte é uma igualdade incondicional de funcionais restritos, com hipótese geométrica (`Good`) sempre descarregada e bijeção explícita nos dois sentidos.

## 5. Eixo 2 — a profundidade e a janela-caixa (pergunta 2 da fita)

**Tese atacada:** `boxSeparated` (módulo II l.239–249): para `B = 2R + max 1 k` e `B + 2 ≤ L`, `WalkBarrierSeparated (S R k) (ext B) (R + 1)` — todo passeio do grafo de plaquetas de uma plaqueta tocando os quadrados marcados até uma tocando o exterior da caixa tem `R+1 ≤ length + 1`.

**Mecanismo verificado:** potencial `d B t = min (t+1) (B+1−t)` (l.75), `depth` como mínimo sobre as quatro coordenadas (l.78); `d_succ` (l.100–110): um passo cíclico muda `d` em no máximo 1 **nas duas direções**, incluindo a volta `L−1 → 0` (aí `0 → 1`) e a saída da caixa `B → B+1` (aí `1 → 0`); `depth_le_of_mem_plaq` (l.151–153): dentro de uma plaqueta, quaisquer dois elos têm profundidades a ≤ 1 de distância (via `Coords`, l.118, e `d_le_of_pair`, l.112); `depth_le_of_walk` (l.156–172): `D(a) ≤ D(b) + length + 1` — o `+1` nasce do caso `nil` (dois elos da mesma plaqueta) e casa exatamente com a convenção `n ≤ length + 1` de `WalkBarrierSeparated`; origens dos quadrados com profundidade `≥ R+1` (`depth_baseA_ge` l.199–210, `depth_baseB_ge` l.214–227); exterior = profundidade 0 (`depth_eq_zero_of_not_inBox`, l.85). Fechamento por `omega`.

**Ataques concretos e pontos decisivos:**

1. **Atalho pela periodicidade.** Tentei um passeio que cruza a costura do toro para alcançar o exterior em poucos passos. O exterior é a laje `{∃ coord ≥ B+1}`; cruzar a costura **já é** chegar ao exterior (`d B (L−1) = 0`), e qualquer passeio que desça de `R+1` a `0` paga um passo por unidade (`d_succ` cobre o passo de volta com variação ≤ 1). O atalho não encurta nada — ele **é** o exterior.
2. **Casts de `baseB` sem unidade na direção errada.** `((R+k : ℕ) : Fin L)` precisa `R+k < L` para não dobrar: segue de `B+2 ≤ L` com `B = 2R+max 1 k` (`2R+max 1 k+2 ≤ L ⟹ R+k ≤ R+max 1 k ≤ L−2−R−… < L` — o `omega` de `depth_baseB_ge` fecha com `Fin.val_cast_of_lt`, l.225). Verificado que nenhum `val` é computado por `mod` escondido: `hv`, `hv1`, `hw` são todos `Fin.val_cast_of_lt` com cotas estritas derivadas de `B+2 ≤ L`.
3. **Contagem primeiro/último passo vs a convenção.** A convenção v62 é `n ≤ length + 1`; a produção é `R+1 ≤ length + 1`. O `+1` do potencial (folga intra-plaqueta no caso `nil`) é precisamente o `+1` da convenção — nenhuma unidade perdida ou ganha na interface com o lema v61 (que consome `WalkBarrierSeparated s r n` e produz `exp(−n/2)`).
4. **R = 0, B+2 = L, caixa pequena demais.** `R = 0`: separação `n = 1` é `1 ≤ length+1` — **verdadeira vacuamente**; as cotas resultantes (§7) são mais fracas que o trivial `|c_M − c_N| ≤ 2`, sem conteúdo falso (observação O3, §10). `B+2 = L`: exterior de uma camada, `d_succ` ainda cobre todos os passos; OK. Caixa pequena: a fórmula `B = 2R + max 1 k` é **forçada** por `R+k ≤ B−R` (profundidade `≥ R+1` no segundo quadrado) — não há folga escondida.
5. **Origens vs vértices.** `boxW`, `ext`, `InBox` e `depth_eq_zero_of_not_inBox` são todos sobre **origens de elos**; `plaquetteTouchesRegion` quantifica sobre elos do `plaqLinkSet`; `depth_le_of_walk` aplica-se a elos — mesma condição nas duas pontas, sem confusão origem/vértice.
6. **Plaquetas degeneradas no passeio.** O grafo inclui `μ = ν` e pares invertidos; `depth_le_of_mem_plaq` quantifica sobre **toda** plaqueta (o `rcases` de `coords_of_mem_plaq` colapsa corretamente com a deduplicação do `Finset`). Atalhos por plaquetas degeneradas só encurtam o passeio — e a cota vale para todos.

**Veredito do eixo: PASS.** Hipótese `B+2 ≤ L` é exatamente a que mantém o exterior não-vazio, os quadrados fora da costura e o passo de volta com variação controlada; nenhuma unidade a mais ou a menos.

## 6. Eixo 3 — o que é medido (pergunta 3 da fita)

**Tese atacada:** `c_L(k) = p_L(k) − u_L²` com `p_L(k) = E_L[F(o,U)·F(o,τ^k U)]` (produto na **mesma** configuração) e o recentramento por translação plena.

**Verificações decisivas:**

1. **Produto não fatorado.** `p` (módulo IV l.79–80) e `H` (l.230–231) avaliam os dois fatores na mesma configuração (`U` e `τ^k U` — um só sorteio). **O primeiro lugar onde uma troca renderia prova falsa é a definição de `p`/`c_eq_p_sub_u_sq` (l.102–114):** substituir o produto por fatores independentes trivializaria `c ≡ 0` e toda a cadeia seria vacuamente "verdadeira". Não há troca: `H` é produto ponto a ponto, e `gibbs_H` (l.235–241) só move o par inteiro por `transAll`.
2. **Caminho/orientação do Wilson.** `facePath = [(μ,+),(ν,+),(μ,−),(ν,−)]` (módulo III l.97); `holonomy_facePath` (l.100–104) computa `U(x,μ)·U(shift x μ,ν)·U(shift x ν,μ)⁻¹·U(x,ν)⁻¹` — a holonomia da plaqueta na orientação padrão (passo para trás lê o inverso no elo recuado, convenção já auditada). `facePath_eq_sqLoop` (IV l.87): a lista é **definicionalmente** a `sqLoop` da v62 (`dir0 = d0 = ⟨0,·⟩`, `dir1 = d1 = ⟨1,·⟩` — verificado nos fontes).
3. **`c = p − u²` e o recentramento simultâneo.** `truncatedCorrelation f g = E[f·g] − E[f]·E[g]`; `c_eq_p_sub_u_sq` precisa `E[F(o)∘τ^k] = u` — vem de `gibbsExpectation_translate` iterada (l.107–113), invariância da expectativa **plena**, sem hipóteses extras (verificado em Translation.lean l.104–107). `gibbs_F_baseA`/`gibbs_F_baseB`/`gibbs_H` (l.215–241) recentram origem → `baseA R` / `baseB R k` por `transAll` (quatro direções, `R` passos; `shiftAll_origin`/`shiftAll_shift2_origin` exatos). **Ponto sensível verificado:** a invariância é aplicada à expectativa **plena**; nunca se reivindica invariância por translação do funcional **restrito** — o que seria falso (a região `ext B` se move com a caixa). A ordem é: recentrar no pleno, comparar pleno com restrito pelo lema v61, e o termo médio restrito morre pelo transporte.
4. **Invariância da lei toda vs janela.** A lei usada nas simetrias é sempre a de Gibbs completa do toro (produto de Haar + ação de Wilson, invariantes por translação — `measurePreserving_translate` + `translateEquiv`, base já auditada). Nenhuma confusão entre a lei restrita e a plena.

**Veredito do eixo: PASS.** O que é medido é exatamente a `truncatedCorrelation` da v62 do par de quadrados; a ponte `c = p − u²` é por invariância plena; o produto nunca se fatora.

---

## 7. Eixo 4 — constantes e uniformidade (pergunta 4 da fita)

**Custo de comparar `p`, `u`, `u²`, `c` — derivação conferida:**

- **`u` (uma face):** lema v61 por volume: `2·1·exp(8·card/113)·exp(−n/2)` com `card ≤ 4` (III l.131–137) e `n = R+1` → `2·e^{32/113}·E(R)` por volume; dois volumes + termo médio nulo (transporte) → `|u_M − u_N| ≤ 4·e^{32/113}·E(R)` (III l.191–245, via IV l.437–444). ✓
- **`p` (produto):** suporte da união `≤ 4+4 = 8` **sem disjunção** (IV l.350–358, via `supportLinkFinset_union_card_le`) → prefator `e^{64/113}`; separação da **união** `S R k` por `boxSeparated` (não só do quadrado A) → `|E_M[H] − E_N[H]| ≤ 4·e^{64/113}·E(R)` (IV l.393–418). ✓
- **`u²`:** `|uM² − uN²| = |uM−uN|·|uM+uN| ≤ 2·|uM−uN| ≤ 8·e^{32/113}·E(R)`, usando `|u| ≤ 1` dos dois lados (IV l.459–466; `abs_u_le_one` via capstone de Wilson da v61 — hipóteses conferidas: sem `hsmall`). ✓
- **`c`:** `K = 4·e^{64/113} + 8·e^{32/113}` (IV l.431, 468–472): a soma `|p_M−p_N| + |uM²−uN²|`. Aritmética fechada por `ring`/`linarith` — conferida à mão. ✓
- **`E(R) = e^{−(R+1)/2}`:** expoente da separação `n = R+1`, direto do enunciado v61. ✓

**Fatores, exponentes, cardinalidades:** o `2` por volume vem do enunciado v61; o `4` é `2+2`; o `8` é `2·4` (derivada discreta de `u²` com majorante 1). Cardinalidades 4 e 8 honestas (união sem disjunção — os dois quadrados podem compartilhar elos quando `k` é pequeno, e a cota não usa que não compartilham).

**Separação dos regimes (pedido explícito da fita):** `abs_c_sub_c_le` (IV l.447–472): `1 ≤ k`, `2R+k+2 ≤ M ≤ N` (aí `B = 2R+k` pois `max 1 k = k`, e `B+2 ≤ M`). `abs_c_sub_c_le_uniform` (l.479–483): `4R+3 ≤ M ≤ N`, `1 ≤ k`, `2k ≤ M`, via `janela_da_meia_volta` (l.475–476). **Aritmética da meia-volta conferida com paridade:** `2k ≤ M` e `4R+3 ≤ M` dão `2R+k+2 ≤ M`; o limiar é **justo**: `M = 4R+2`, `k = 2R+1` (meia-volta exata: `2k = M`) satisfaz as premissas fracas mas `2R+k+2 = 4R+3 > M` — a **rota** falha por uma unidade. Isto é falha de hipótese da rota, não contraexemplo da cota (a cota poderia valer por outra rota; o candidato não a reivindica fora do alcance).

**Independência de k e dos lados:** no alcance uniforme, o lado direito `K·E(R)` não contém `k`, `M`, `N` — apenas `R`. O preço está nas premissas (`4R+3 ≤ M`, `2k ≤ M`), não na cota. Remover uma unidade do limiar invalida a aplicação, não a matemática — distinção preservada.

**Veredito do eixo: PASS.**

## 8. Eixo 5 — a passagem ao limite (pergunta 5 — ALVO ESPECIAL)

**Tese atacada:** para cada `k ≥ 1` fixo, `cseq n = c_{n+1}(k)` é Cauchy (V l.82–100), converge para `cinf(k)` único (l.103–117), com erro `|c_M(k) − cinf(k)| ≤ K·E(R)` a volume finito (l.121–131) e cota herdada `|cinf(k)| ≤ 3·e^{48/113}·e^{−(k−1)/2}` (l.140–148).

**Refiz o argumento ε–Cauchy como a fita mandou** — sem assumir que limitada converge, sem monotonicidade, sem medida infinita:

1. Dado `ε > 0`, escolhe-se `R` com `K·E(R) < ε`: existe porque `E(R) ≤ 2/(R+3)` (V l.58–67, de `exp y ≥ 1+y` — manipulação de inversos conferida: `inv_le_comm₀` aplicada na direção correta) e `2K/(R+3) → 0` por arquimedeanidade (`exists_nat_gt`, l.69–79; o `nlinarith` final: `2K < εR ⟹ 2K < ε(R+3)`, correto).
2. Com `R` em mãos, o limiar `N₀ = max (4R+3) (2k)` (l.88). Para `m, n ≥ N₀` (suponha `m ≤ n`): os volumes `M' = m+1`, `N' = n+1` satisfazem `M' ≤ N'`, `4R+3 ≤ M'`, `2k ≤ M'` (l.93–94) — logo `abs_c_sub_c_le_uniform` dá `|c_{m+1}(k) − c_{n+1}(k)| ≤ K·E(R) < ε` (l.95, 99). O caso `n < m` por `abs_sub_comm` (l.100).
3. **É um módulo de Cauchy explícito**: `N₀(ε, k)` construído antes dos índices. Não se invoca Bolzano-Weierstrass, não se invoca monotonicidade, não há medida em volume infinito em lugar nenhum — cada termo vive num toro finito com medida de probabilidade, e o argumento é puramente a cota uniforme da Pedra IV. A completude de ℝ entra só no fim, por `cauchySeq_tendsto_of_complete` (Mathlib), para **nomear** o limite (`cinf`, l.103–105, via `Classical.choose`).

**Disciplina de quantificadores (o coração do ataque):**

- A ordem é `k` (hipótese do teorema, **fixo** antes da sequência existir) → `ε` → `R(ε)` → `N₀(ε, k)`. A dependência de `N₀` em `k` é **legítima**: `k` é parâmetro, não variável do limite.
- **Exemplo de troca ilegítima (pedido da fita) e por que o enunciado real a evita:** seria ilegítimo reivindicar `∀ ε > 0, ∃ N₀, ∀ m,n ≥ N₀, ∀ k ≥ 1: |c_m(k) − c_n(k)| < ε` (Cauchy uniforme em **todo** `k`). A rota não o sustenta: o limiar `2k ≤ m` falha para `k > m/2`, e na diagonal `k = m` (volta inteira) `τ^k = id`, `c_m(m)` é a variância do quadrado — sem decaimento. O candidato **não** faz essa troca: `k` entra como hipótese de cada teorema (`hk : 1 ≤ k`), e a "uniformidade" reivindicada é outra coisa — cota **independente de k dentro da janela** `2k ≤ M`, não convergência uniforme sobre todos os `k`. Distinção respeitada nos três teoremas D1/D3/D4.
- **Trocar M e N:** o lema de comparação exige `M ≤ N`; a prova de Cauchy trata as duas ordens (`le_total` + `abs_sub_comm`). ✓
- **k fixo vs k seguindo o lado:** só o primeiro é reivindicado. ✓

**Domínio e unicidade de `cinf`:** definida apenas para `hk : 1 ≤ k` — **nada é definido em `k = 0`** (l.102–105, o cabeçalho diz expressamente; em `k=0` a correlação é a variância e a Pedra 62 mostrou que o predicado morre nas voltas inteiras — a exclusão é a escolha correta). Unicidade por `tendsto_nhds_unique` (ℝ é Hausdorff) — qualquer limite da sequência é `cinf` (l.113–117). ✓

**Erro a volume finito (D3, l.121–131):** `M` e `k` fixos; `|c_M(k) − cseq n| → |c_M(k) − cinf(k)|` por continuidade; para `n ≥ M` vale `|c_M(k) − c_{n+1}(k)| ≤ K·E(R)` (mesma cota uniforme, com `M ≤ n+1`, `4R+3 ≤ M`, `2k ≤ M`); `le_of_tendsto` (com `atTop` não-trivial) herda `≤ K·E(R)` para o limite. O lado direito **não depende de N** — passa ao limite legitimamente. Sem troca de quantificadores: a hipótese `4R+3 ≤ M` é dada antes do limite. ✓

**Herança da cota v62 (D4) — cadeia defeq verificada elo a elo (ataque mais perigoso, porque `exact` esconderia uma lacuna defeq):**

- `c μm L β χ k = truncatedCorrelation (F χ o) (fun U => F χ o (τ^[k] U))` (IV l.83–84).
- `F χ o U = wilsonLoop χ U o (facePath d0 d1)` por definição (III l.107–108), e `facePath d0 d1 = ShiftedSquareSeparation.sqLoop` por `rfl` (IV l.87) — listas idênticas, direções idênticas (`d0 = dir0`, `d1 = dir1`, conferido nos fontes v62 l.72–73).
- Segundo observável: `fun U => F χ o (τ^k U) = fun U => wilsonLoop χ ((translate dir2)^[k] U) o sqLoop` — `τ = translate dir2` por definição (IV l.71–72), e o enunciado v62 tem a translação **na configuração** (ShiftedSquareSeparation l.420), exatamente como `c`. **Sem necessidade de `wilsonLoop_sqLoop_translate_iterate` neste ponto** — a forma já casa diretamente. (Esse lema é usado em `F_translate_iterate`, para o recentramento, não para a herança.)
- Aplicação (V l.137): `abs_truncatedCorrelation_sqLoop_le_uniform μm hβ mχ hχabs hsmall (origin L) hk hkL` com `x := origin L`, `1 ≤ k`, `2k ≤ L` — argumentos na ordem do enunciado v62 (l.414–421). Cota herdada: `3·e^{48/113}·e^{−(k−1)/2}` — taxa em `k−1` da Pedra 62, não confundida com a taxa em `R+1` da comparação entre volumes (o cabeçalho da v62 já declarava a não-optimalidade de `k−1`; aqui é herdada como está).
- D4 propriamente: `|cseq n| → |cinf|` e eventualmente (`n ≥ 2k`) `|c_{n+1}(k)| ≤ 3·e^{48/113}·e^{−(k−1)/2}`; `le_of_tendsto` herda. ✓

**k = L vs a obstrução de periodicidade da v62 (pedido explícito):** a v62 provou que `HasLatticeMassGap` **falha** em todo toro: em `k = jL` a correlação volta à variância (testemunha de sinal), e `k = 0` é satisfeito trivialmente. Isto não contradiz D4: o limite é a `k` **fixo** com `L → ∞` — a diagonal `k = L` nunca é visitada (para cada `k`, a sequência eventualmente vive em `L ≥ 2k`, longe da volta inteira, que ocorre num único índice inicial `L = k`). A obstrução de periodicidade é um fato sobre predicados **uniformes em k a volume fixo**; `cinf` é o limite de uma família escalar a `k` fixo. Objetos diferentes, regimes disjuntos — e o módulo **não** reivindica recuperar `HasLatticeMassGap` (cabeçalho V l.27–34). A coexistência é consistente: `|cinf(k)| ≤ 3·e^{48/113}·e^{−(k−1)/2}` é compatível com a falha do predicado em todo volume finito.

**Indexação `n+1`:** cobre todos os lados `L ≥ 1`; `Filter.atTop` sobre `n` é o mesmo limite que sobre `L`; `NeZero (n+1)` por instância (ponto de confiança de compilação, §10-O1). ✓

**Veredito do eixo: PASS — sobreviveu ao assalto dedicado.** A passagem ao limite é um Cauchy de módulo explícito com quantificadores na ordem legítima; a herança v62 é defeq verificada; a convivência com a obstrução de periodicidade é consistente e não-explorada.

## 9. Eixo 6 — escopo (pergunta 6 da fita)

**A afirmação mais forte que os tipos sustentam:** para cada `k ≥ 1` fixo, no regime `0 ≤ β ≤ 1/40000` com `χ` mensurável e `|χ| ≤ 1` (e as instâncias de grupo mensurável e medida de probabilidade das v50–51), a família escalar `c_L(k)` (a `truncatedCorrelation` v62 de dois quadrados elementares a distância `k` na direção 2, no toro de lado `L`, espaçamento de rede fixo) converge a um único `cinf(k) ∈ ℝ`; com erro explícito `|c_M(k) − cinf(k)| ≤ K·E(R)` sempre que `4R+3 ≤ M` e `2k ≤ M`; e com a cota herdada `|cinf(k)| ≤ 3·e^{48/113}·e^{−(k−1)/2}`.

**Uma afirmação mais forte que os dados NÃO estabelecem** (e o candidato não faz): que `cinf(k)` seja a correlação de **algum** estado de Gibbs de volume infinito — não há construção de medida limite (sem consistência de Kolmogorov, sem subsequência de medidas, sem teorema de Riesz), muito menos unicidade ou mixing de tal estado. Também não estabelecidos e não reivindicados: especificação coerente de todos os observáveis locais (o limite é de **uma** família escalar de um par de observáveis); mass gap espectral ou `HasLatticeMassGap` (que falha em todo toro finito, pela v62, e não é recuperado aqui — nem poderia, pois é predicado de volume fixo uniforme em `k`); limites para loops gerais; limite de contínuo (o espaçamento é fixo).

**Conferência com o mandamento da fita** ("não exigir como condição de aprovação aquilo que não foi reivindicado"): os cabeçalhos dos cinco módulos declaram explicitamente o que não é reivindicado (I l.38–43, III l.29–32, IV l.38–43, V l.27–34), e o que é reivindicado está nos tipos. Aprovação pelo que está nos tipos: **PASS**.

**Veredito do eixo: PASS.**

---

## 10. Observações sem impacto no veredito (nenhum defeito; ambiguidades e sugestões marcadas)

**Defeitos: nenhum encontrado.**

- **O1 (confiança de compilação, sem execução Lean).** A resolução da instância `NeZero (n+1)` em `cseq`/`abs_c_le` (V l.55, 137–148), os `rfl` estruturais (`facePath_eq_sqLoop` IV l.87, `F_eq` IV l.91, `S_eq_union` IV l.321, `r_boxW_eq_ext` III l.81), os fechamentos `omega`/`nlinarith`/`positivity` e a saída dos blocos `#print axioms` não foram verificados por execução — foram verificados por leitura contra as definições da base (todas as cadeias defeq críticas conferidas elo a elo em §8). Nada sugere problema; registro por transparência, não como objeção.
- **O2 (sugestão cosmética).** `hw2` em `sqLoop_agree_B` (IV l.280–281: `((R : Fin M) + (k : Fin M)).val = R + k`) não parece carregar peso nas reescritas seguintes (os deslocamentos do quadrado são nas direções 0 e 1, cobertos por `hv`/`hv1`; a coordenada 2 usa `hw`). Provável sobra defensiva. Sem impacto.
- **O3 (observação de conteúdo).** Em `R = 0` a separação `n = 1` é verdadeira vacuamente (`1 ≤ length+1` sempre) e as cotas resultantes (`K·e^{−1/2} ≈ 10,7`) excedem o trivial `|c_M − c_N| ≤ 2` — o conteúdo começa em `R ≥ 1`. Não é defeito (nada falso é provado), mas convém ao leitor saber onde as cotas passam a morder. O mesmo vale para `E(R)` grande em `R` pequeno no teorema D3.
- **O4 (observação de generalidade).** O transporte (módulo I) está provado para janela `Good` arbitrária, mas toda a cadeia downstream usa `W = boxW B`. O caso `W = ∅` colapsa para observáveis constantes (sem conteúdo explorável) — verificado em §4.5. Sugestão: se uma Pedra futura quiser janelas não-caixa, o ponto a revisitar é `faces_WN_eq_image` com a nova forma de `Good`.
- **O5 (terminologia).** O cabeçalho do módulo III chama o lema de estabilidade de "v61" e o do módulo IV fala em "regime das Versões 50–51" para as mesmas hipóteses analíticas. São o mesmo lema e o mesmo regime (conferido: ActivityRestrictionStability l.61–79); a variação de nomenclatura é herdada do histórico do projeto. Ambiguidade cosmética apenas.
- **O6 (escopo da unicidade).** `cinf_unique` é unicidade do limite **da sequência** (qualquer limite de `cseq` é `cinf`) — não unicidade de estado. O cabeçalho V diz isso expressamente ("the uniqueness is that of the limit of a sequence"). Registrado para que nenhuma leitura posterior infliete o enunciado.

## 11. Limites desta revisão

1. **Sem execução Lean nesta revisão**: nenhuma verificação de kernel, elaboração ou `#print axioms` — toda a análise é leitura adversarial do texto-fonte contra as definições da base (custódia byte-a-byte verificada em §1). Se uma execução futura revelasse erro de compilação, este parecer caducaria no ponto correspondente.
2. A base v62 é tomada como já auditada (Pedras 50–62, vereditos anteriores); verifiquei as interfaces **nos pontos de uso**, não reauditei os corpos das provas da base.
3. A assinatura SSH do commit não foi verificada criptograficamente (nível L3, como nas pedras anteriores); a custódia de conteúdo é independente dela.
4. A instância auditora é a mesma que assinou os pareceres anteriores da série (continuidade da fita); este relatório não deriva nada de conversas paralelas.
5. Este parecer cobre exatamente os cinco módulos do candidato `50dec45…` contra a fita 63-K-ADV. Não é auditoria do repositório, do lakefile além do hunk anunciado, nem de qualquer Pedra futura.

**Veredito final: PASS NO ESCOPO** — para o candidato `50dec45890f977c4d75d85f750292b76a330d63c`, nos seis eixos da fita, com o alvo especial (passagem ao limite) sobrevivendo ao assalto dedicado. Nenhum defeito; seis observações sem impacto (§10).

Bytes e SHA-256 deste relatório constam **fora** dele, na mensagem de entrega.

**HARD STOP.** Leitura adversarial, sem execução Lean, alteração de candidato, publicação, integração ou Pedra 64.
