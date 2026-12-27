# ERRATA 68-K-ADV-C1 — retificações ao RELATORIO_68-K-ADV.md

**Autor:** Kimi (Moonshot AI) · **Data UTC:** 2026-12-27 · **Objeto C:** `29824ba7a89556405d2552a4c08366db3eb4be35` (inalterado) · **Documento retificado:** `RELATORIO_68-K-ADV.md` (24.347 B, SHA-256 `8a1ddde7…fa2d`), preservado byte a byte.

**Modalidade desta passada:** leitura documental e contas próprias apenas; sem repetição de build, sem edição de C, matrizes ou originais; nenhum script arquivado executado. Custódia da C1: CRC limpo; `SHA256SUMS.txt` 12/12 OK; cobertura exata exceto o próprio manifesto (12 arquivos: fita + 11 em `material/`); identidade dos originais conferida contra o transporte original da Pedra 68 (oito módulos, `WilsonBlockLaw.lean` e `stone68_candidate.diff` byte a byte idênticos; o relatório recebido confere com o meu original entregue em `/mnt/agents/output/`). Nada divergiu.

Os três pontos da fita são **aceitos** (dois como retificação da minha redação, um como reforço de justificativa). Nenhum toca o objeto C; **o veredito PASS NO ESCOPO é mantido**.

---

## Ponto 1 — §0: "399 idênticos", não "400 intocados" — ACEITO

A fita tem razão: dos 400 arquivos rastreados de S67, **399 permanecem idênticos e `Phase3/lakefile.toml` foi alterado** (uma linha substituída — a linha única de `globs`, estendida com os oito novos módulos), mais **oito adições** `100644` em `Phase3/LatticeGauge/`, totalizando 408. Meu §0 escreveu "os 400 anteriores intocados", o que é falso para o lakefile. A formulação correta, que substitui aquela frase:

> **Inventário:** 400 blobs em S67 → 408 em C; **399 arquivos pré-existentes idênticos**, `Phase3/lakefile.toml` alterado (uma linha de `globs` substituída), **oito adições** `100644`; os **152 módulos anteriores** permanecem intactos (nenhum está entre os 9 caminhos do diff nominal).

Base da conferência (já obtida na passada original, sem repetição de build): o diff nominal `S67..C` tem exatamente 9 caminhos (`M lakefile.toml` + 8 `A`), e a linha substituída conserva os 152 nomes anteriores acrescentando os oito novos. **Impacto no veredito:** nenhum — correção de redação do inventário.

## Ponto 2 — §9, braço do plano: prova completa com suporte comum — ACEITO e reescrito

A crítica é procedente: `hᵣ` depende de `r` **e do suporte**, e a retirada exata do fator `h` por `KΛ_mul_left` vale **no mesmo bloco**; a minha redação trocava `s` por `s ∪ t` de um lado só, sem justificativa. A prova retificada segue inteira.

**Enunciado (consequência minha, não formalizada em C — não atribuo ao candidato):** sob as hipóteses de positividade de C (`Regime β χ`, `HasLocalLaw μm β χ μ`, `[μm.IsInvInvariant]`, `IsClassFunction χ`, `∀ g, χ g⁻¹ = χ g`), sejam `f` admissível (`IsLocal f s C`, `Pos s`) e `h` local no plano (`IsLocal h t D`, `Plane t`, `|h| ≤ D`). Então `B μ (fh) (fh) ≤ D² · B μ f f`.

**Prova com suporte comum.** Seja `s' := s ∪ t`.
1. **Admissibilidade no suporte comum (dos dois lados).** `Pos s'` por `Pos.union` (`Pos s` e `Plane t ⇒ Pos t`). `f` é `IsLocal s' C`: monotonia de suporte (`IsLocal.mono` — concordância em `s'` implica concordância em `s`; mesma mensurabilidade, mesma cota). `fh` é `IsLocal s' (C·D)` por `IsLocal.mul` (suporte `s ∪ t = s'`, cota `C·D`). Logo **ambos** `f` e `fh` satisfazem, com o **mesmo suporte `s'`**, as hipóteses de `B_sub_hh_le` em todo `r`. Não há troca unilateral: o suporte comum é assumido nos dois lados desde o início.
2. **Retirada exata do fator h no bloco de `s'`.** Seja `e := blockOf (A r s')`. Os elos de `range e` têm `z > 0` (definição de `A`); `h` só lê elos de `z = 0`; logo `h (updF e U g) = h U` para todo sorteio `g` (`depends_updF`), e `KΛ_mul_left` (WilsonBlockLaw:372) dá, **no mesmo bloco `e`**: `KΛ e (h·f) U = h U · KΛ e f U`. Avaliando em `planeOnly U` (que fixa os elos do plano, logo `h (planeOnly U) = h U`): **`hᵣ r s' (fh) = h · hᵣ r s' f` pontualmente**, com os dois `hᵣ` tomados no suporte comum `s'`.
3. **Aproximação dos dois lados no mesmo suporte.** Por `B_sub_hh_le` aplicado a `f` (suporte `s'`, cota `C`): `|B(f,f) − ∫ (hᵣ r s' f)² dμ| ≤ 2C·ε β C s' r`. E a `fh` (suporte `s'`, cota `C·D`): `|B(fh,fh) − ∫ (hᵣ r s' (fh))² dμ| ≤ 2CD·ε β (C·D) s' r`.
4. **Por que o suporte não varia com r e por que o erro morre.** O suporte `s' = s ∪ t` é **fixo** (funções dadas); o que cresce com `r` é a região `inside r s'` e portanto o bloco `A r s'` — mas a cota `ε β C s' r = 2C·|s'|·q(β)^r` depende de `r` apenas via `q^r`, com `|s'|` constante e `0 ≤ q < 1` (regime), logo `ε → 0` nos dois lados. (O suporte plano do preditor, `planeSupp r s'`, pode crescer com `r` — irrelevante para a estimativa; cada `hᵣ` é `IsPlane` em todo `r`.)
5. **Passagem ao limite.** Pelo passo 2: `∫ (hᵣ(fh))² dμ = ∫ h²·(hᵣ r s' f)² dμ ≤ D² ∫ (hᵣ r s' f)² dμ` (pois `h² ≤ D²` pontualmente e `(hᵣ f)² ≥ 0`). Tomando `r → ∞` com o passo 3: `B(fh,fh) ≤ D²·B(f,f)`. ∎

**Alternativa independente (fator plano `√(D²−h²)` e positividade).** Seja `g := √(D² − h²)`. Como `|h| ≤ D`, o radicando é não-negativo; `g` é mensurável (composição de `√` contínua com mensurável), `|g| ≤ D`, e `g` só lê `t` — logo `IsLocal g t D` e `Plane t`, portanto `Θ g = g` (`Θ_of_plane`). Então, por `B_plane_right` e linearidade:
`D²·B(f,f) − B(fh,fh) = ∫ f·Θf·(D² − h²) dμ = ∫ f·Θf·g·Θg dμ = B(fg, fg) ≥ 0`
por `B_self_nonneg` aplicado a `fg` (`IsLocal (fg) s' (C·D)`, `Pos s'`). A desigualdade sai em **um passo**, sem preditor nem limite — confirmação independente do mesmo resultado. (Conferência numérica da identidade `D²B(f,f) − B(fh,fh) = E[f·Θf·(D²−h²)]` no modelo de sinais: exata.)

**Consequência própria declarada:** `B(f,f) = 0 ⇒ B(fh,fh) = 0` para `h` plano (a nulidade preserva-se sob multiplicação plana). Repito: esta parte do desafio é **conclusão minha** usando peças auditadas de C; C não a enuncia, e nada disto é ônus ou defeito do candidato. **Impacto no veredito:** nenhum.

## Ponto 3 — Braço fora do plano: justificativa na própria medida; distinções pedidas — ACEITO

**(a) `E[YZ] = 0` na própria medida, sem enumeração.** Com `Y = R 1`, `Z = R (−1)`: o cancelamento por um elo do próprio candidato (`integral_mul_R_eq_zero`, WilsonSignPhotograph:183) se aplica com `j = 1`, `ℓ = ℓ1 = (((1,0,0,0)), (1:Dir)) ∈ faceLinks (p 1)` (`ℓ1_mem`), `r = Z` local em `faceLinks (p (−1))` com cota 1 (`isLocal_Z`), e `ℓ1 ∉ faceLinks (p (−1))` (`disjoint_p1m` — verificado: os suportes são disjuntos). Logo **para toda** `μ` com `HasLocalLaw signLaw 0 signChar μ` — em particular `μ0` — `E[YZ] = ∫ Z·R 1 dμ = 0`, pela identidade de um elo (`integral_mul_eq_integral_mul_K`, `K_beta_zero`, `P_one`, `word_update_sign`, `integral_signLaw`). O contraexemplo fica assim justificado **na própria medida**, sem apelo a enumeração: `B(Y,Y) = 0` e `B(Y·Y, Y·Y) = B(1,1) = 1 > 0`.

**(b) Passagem explícita da enumeração para a rede (registro da verificação independente).** A enumeração das 2¹² configurações que apresentei no relatório é justificada assim: a lei local a `β = 0` fixa a probabilidade de **todo evento local** `A` nos 12 elos como o valor de `P`/`w`, que a `β = 0` (`KΛ = P`) é a medida produto `signLaw^12` (`piLaw`); e as funções envolvidas (`X, Y, Z, F, H`) tomam valores em conjuntos finitos (`{±1, 0, 2}`), logo suas esperanças são combinações lineares finitas de probabilidades de eventos locais — determinadas pela lei local. Portanto a marginal conjunta dos 12 elos em qualquer `μ` com a lei local a `β = 0` **é** o produto de `signLaw`, e a enumeração finita computa exatamente as esperanças na rede infinita. A enumeração confirma (não substitui) a prova por um elo: `E[YZ] = 0` reconfirmado.

**(c) Distinção "falha em geral" ≠ "falha para todo h".** Meu braço fora do plano prova a **falha em geral**: *existe* `h` local limitado na metade positiva (fora do plano) — a saber `h = Y` — para o qual a desigualdade e a preservação da nulidade falham. **Não** afirmo que falhe para todo `h` fora do plano: para `h` no plano vale sempre (Ponto 2), e pode valer para vários `h` fora do plano (p.ex. `h` constante, ou `h` com `h·Θh ≥ 0` e outras estruturas); o que está refutada é a tese geral irrestrita, por testemunho explícito único — que é o que basta.

**(d) Precisão sobre `[NeZero n]` — revisão aceita, com a separação pedida:**
- **Assinatura:** `uChar` **não** carrega `[NeZero n]` (o corpo `Re(tr g)/n` não usa a instância; divisão por `0` em `ℝ` é `0`); por isso `uChar_inv` pode omiti-la e elaborar. Confirmado na base (UnitaryChar:22) e coerente com o candidato.
- **Uso pela rota escolhida:** quem consome a instância é a **rota do regime** — `abs_uChar_le_one` (prova usa `0 < n`) e `uChar_one` (`n ≠ 0` para `n/n = 1`); `regime_uChar` as empacota e todas as instâncias `unitary_*` herdam via `Regime`. A rota `haarU`/`muInf` em si não exige `NeZero`.
- **Necessidade lógica:** estrita dos enunciados, **não** é necessária — em `n = 0`, `uChar = 0` e `|uChar| ≤ 1` vale degeneradamente; a instância é exigência da prova escolhida e da **normalização intencional** `χ(1) = 1` (não-degenerescência do caráter), não da verdade matemática das cotas. A redação retificada para o comentário do cabeçalho (linha 29) fica: "`[NeZero n]` é usado pelo regime e pelas cotas (`abs_uChar_le_one`, `uChar_one`), não pela definição de `uChar`; `uChar_inv` não o usa." Mantida a classificação: imprecisão de linguagem, sem efeito nos tipos.

**Impacto no veredito:** nenhum. O objeto C não é tocado por nenhum dos três pontos; as retificações são da minha redação e das minhas justificativas. **Veredito mantido: PASS NO ESCOPO** em C = `29824ba7a89556405d2552a4c08366db3eb4be35`.

**HARD STOP documental.**
