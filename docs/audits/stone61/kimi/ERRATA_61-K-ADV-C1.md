# ERRATA_61-K-ADV-C1 — Precisões ao RELATORIO_61-K-ADV.md

**Sobre:** `RELATORIO_61-K-ADV.md` (18.367 bytes, SHA-256 `ded8af597aa410be74ac17d930196a8580fba7b66065be12c086b9d5d4a62d67`), primeira revisão adversarial por leitura do candidato `bbff85082a694d9ca136b488e6d1a6973002c1bf` (Pedra 61).
**Origem das observações:** coordenação (`PEDIDO_C1_KIMI_61.md`, transmitido por Ju). Os dois pontos são da coordenação, posteriores à primeira passagem; não são descobertas minhas.
**Modalidade da revisão e desta errata:** leitura adversarial, **sem execução Lean**, sem novo build; as verificações desta errata são leituras de definições no checkout do pai (`3c91be1c…`, tag pública `Zenodo-v60`) e recomputações de custódia já registradas.
**Data desta errata:** 2026-11-29, 18:18 UTC (2026-11-30, 02:18 no fuso UTC+8 do ambiente — fuso declarado).
**Preservação:** parecer original, candidato e pacote intactos, byte a byte; este é documento separado.

**Concordância:** concordo com os dois pontos. Ambos refinam imprecisões minhas — o §4 abreviou "no máximo uma classe" como "um ponto", e o §3.3/§5.5 apresentou `f ≡ 0` sem explicitar os dois fatos geométricos nem a justificação do valor zero. Registro a avaliação item a item.

---

## C1.1 — §4 do parecer: família vazia dá **no máximo** uma classe

**O que o parecer dizia:** "m = 0 (custo zero, quociente colapsa a componente num ponto)".

**A precisão da coordenação, conferida por mim na fonte:** com `m = 0`, `Reaches R r a b` (definição da 59, lida no módulo-fonte) quantifica sobre todo polímero e exige que mudança de fator efetivo seja testemunhada por um índice `i : Fin 0` — inexistente. Logo todo membro `x` da componente tem `touchFactor R x.prof η = touchFactor R aref η` para **todo** `η`, e por `toClass_eq_iff` (61) todos os membros têm a mesma classe: **no máximo uma**. "Exatamente uma" exige exibir um membro ou assumir a componente habitada — o que não segue de hipótese alguma, pois a referência não precisa estar em [0,1]:

- **Componente vazia com `m = 0`:** seja `η` um polímero que toca `R` (testemunha explícita na forma da errata 60-C1: o singleton de uma plaqueta admissível cujo `plaqLinkSet` contém um link de `R`) e `aref η = 2`. Um membro `x` precisaria de `touchFactor R x.prof η = touchFactor R aref η = 2`; mas como `η` toca `R`, `touchFactor R x.prof η = x.prof η ≤ 1` — contradição. Zero membros, zero classes.
- **`R = ∅` (caso distinto, como a coordenação separa):** todos os fatores efetivos são `1` (o `if` de `touchFactor` nunca dispara, definição da Pedra 55), `Reaches` vale entre quaisquer perfis, e o perfil constante `0` pertence à componente de **qualquer** referência. Componente habitada, todos com os mesmos fatores: **exatamente uma classe**.

**Correção adotada:** o item do §4 deve ler-se "m = 0 (custo zero; o quociente colapsa a componente em **no máximo um ponto** — zero classes se a componente for vazia, exatamente uma se habitada; com R = ∅ a componente é sempre habitada e há exatamente uma classe)".

**Impacto:** documental. Nenhum teorema do módulo foi afetado — o módulo nunca afirmou não-vacuidade (o parecer mesmo registrou isso no §3.1 e o cabeçalho do módulo em "Not required anywhere"). Veredito inalterado.

## C1.2 — §3.3 e §5.5: o contraexemplo `f ≡ 0`, agora com os fatos geométricos e a separação de afirmações

**A precisão da coordenação:** a ideia funciona, mas "exemplo concreto" exige explicitar (i) que um mesmo polímero testemunha a diferença dos fatores em `R` e (ii) que toda mudança efetiva tem alcance pela família; e separar "valores iguais" (rota Lipschitz com constante zero) de "valor igual a zero" (rota do numerador marcado).

**Construção explícita, conferida definição por definição no checkout do pai** (é a escolha sugerida pela coordenação; verifiquei cada passo):

1. **Geometria:** `ℓ : Link N` qualquer (`Link N = Site N × Dir`, `Dir = Fin 4`); `p` uma plaqueta admissível com `ℓ ∈ plaqLinkSet p` (construção por casos de `μ.val` como na errata 60-C1, usando `admissiblePlaquettes` = filtro `μ.val < ν.val` e `shiftBack`); `η₀ := ⟨{p}, ⋯⟩ : Polymer N` (singleton, `IsPlaquettePolymer` via `connectedWithin_refl`).
2. **Parâmetros:** `m = 1`, `R = r 0 = {ℓ}`, `n 0 = 0`, referência e primeiro perfil constantes `0`, segundo perfil constante `1` (ambos em [0,1]).
3. **Fato (ii) — alcance:** `touchFactor {ℓ} c η = if typedTouchesSupport η {ℓ} then c η else 1`. Se os fatores de `0` e `1` diferem em `η`, o `if` disparou — logo `η` toca a própria região `r 0 = {ℓ}` (testemunha `i = 0`). Toda mudança efetiva tem alcance pela família: `Reaches R r 0 1` vale, e ambos são membros da componente da referência `0`.
4. **Fato (i) — testemunha da diferença:** `ℓ ∈ plaqLinkSet p = blockLinkSupport {η₀}`, logo `typedTouchesSupport η₀ {ℓ}` vale e `touchFactor R 0 η₀ = 0 ≠ 1 = touchFactor R 1 η₀`. O **mesmo** `η₀` distingue os fatores em `R`; por `toClass_eq_iff` (61), classes distintas; por `toClass_ne_iff`, custo positivo.
5. **Separação na escala zero:** se a rota analítica for usada, `hsep` pede `WalkBarrierSeparated s (r 0) (n 0)`; pela definição (`WalkSeparation.lean`, l.49–54), com `n 0 = 0` a obrigação é `0 ≤ w.length + 1` para todo passeio `w` — verdadeira trivialmente. ✓ (conferido na fonte, como a coordenação indicou)
6. **As duas afirmações, separadas:**
   - **Valores iguais (rota Lipschitz):** com `f ≡ 0`, `Cf = 0` satisfaz `|f| ≤ Cf`; `0 ≤ Cf` derivado; `compactConst hCf s = 0` e `twoTermConst hCf s = 0`. As cotas Q4 da 61 dão `|classFunctional … p − classFunctional … q| ≤ 0 * dist p q = 0` — os valores das duas classes distintas são iguais. Isto **já basta** para refutar a implicação universal "valores iguais ⇒ classes iguais".
   - **Valor igual a zero (rota do numerador marcado), conferida por mim na fonte:** com `f ≡ 0`, o integrando `f U * ∏ …` de `markedRawFamilyWeight` (`ObservableGas.lean`, l.85–92) é identicamente zero, logo o integral é zero e `markedRawFamilyWeight μm β χ 0 s Γ = 0` para toda família `Γ`; então todo somando de `profileMarkedGas` (`ActivityProfileDamping.lean`, l.390–393) é `profileWeight … * 0 = 0`, a soma é zero, e `profileExpectation` (l.399–401) é quociente de numerador zero — valor `0` para todo perfil. Por `classFunctional_toClass_eq_profileExpectation` (61), `classFunctional … = 0` em toda classe.
7. **Escopo da refutação:** o exemplo refuta a **implicação universal** (existem dados — `f ≡ 0` — e uma componente com duas classes distintas de mesmo valor); **não** afirma que todo funcional deixa de ser injetivo em todo domínio, e o parecer não o apresentou assim. Na mesma linha do registro da coordenação: o fato de a seção "Limits" do módulo não reivindicar injetividade não é um teorema de impossibilidade — é ausência de reivindicação, corretamente declarada.

**Registro de fontes (modalidade), conforme pedido da coordenação:** nesta revisão e nesta errata, li **diretamente** os fontes do projeto no checkout do pai (o módulo da 61; `OptimalGeometry` da 60; `OptimalCover` da 59; `ActivityProfileDamping` e `ActivityProfileDampingLocality`; `ObservableGas`; `WalkSeparation`; `PlaquetteConnectivity`; `PlaquetteActivity`; `PolymerGeometry`; `PolymerGas`; `Basic`; `WilsonLoop`; `RestrictedGas`; `ObservableBlockFactorization`; `KPCoefficients`). Os lemas **Mathlib** que o módulo usa (`SeparationQuotient.mk_eq_mk`, `Metric.inseparable_iff`, `SeparationQuotient.dist_mk`, `lift`, `lift_mk`, `surjective_mk`, `dist_pos`, `LipschitzWith.*` etc.) foram conferidos apenas **nos usos dentro do módulo** — não abri arquivos da Mathlib nesta bancada (o pacote não a inclui); minha leitura dessas assinaturas é por conhecimento de treinamento da API, coerente com os usos, sem verificação local. É exatamente por isso que a limitação L1 (sem execução Lean, elaboração não observada) permanece parte do parecer.

**Impacto:** documental. O contraexemplo fica agora com geometria explícita e com as afirmações separadas (valores iguais por Lipschitz-zero; valor zero pelo numerador). Nada muda nos enunciados do módulo nem na avaliação de que o módulo corretamente **não** reivindica a recíproca. Veredito inalterado.

---

## Reavaliação do veredito

Os dois pontos são precisões de rigor do parecer — "no máximo uma classe" em vez de "um ponto" (C1.1) e explicitação geométrica e de justificação do contraexemplo (C1.2). Concordo com ambos pela definição pertinente em cada caso; nenhum toca o candidato, as provas, as interfaces ou a custódia.

**Veredito mantido: PASS NO ESCOPO** para o candidato `bbff85082a694d9ca136b488e6d1a6973002c1bf`, sob as mesmas limitações L1–L3 do parecer original.

Parecer original, candidato e pacote preservados e inalterados; esta errata é documento separado. Nenhuma escrita no candidato ou no remoto, nenhuma publicação.

**HARD STOP.**
