# ERRATA 70-K-ADV-C2 — revisão pontual do ponto 2(a) da C1

**Autor:** Kimi, papel: revisor adversarial independente · **Data UTC:** 2026-12-30 · **Alvo congelado C:** `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9` · **Pai S69:** `121378ea4a976be432efdc514d3e304ac1da7203`

**Natureza.** Retificação do parecer e da ERRATA 70-K-ADV-C1, ponto 2(a). C permanece intacto. **O juízo sobre C não muda; a extensão de F2 a `k = 0` fica refutada; as duas provas externas de §9, no domínio enunciado, não são afetadas.**

**Custódia.** SHA-256 externo conferido antes da extração (`ed291bed…1546`); CRC limpo; caminhos únicos; manifesto **6/6 OK**. Parecer e C1 **byte a byte idênticos** aos meus congelados (`0a00d93a…efd6`, `65f4fb7d…8076`); `ORIGINAIS/Fita70Kimi.zip` confere com o transporte original (`ba40e7f2…438a2`, 39/39 registrados na rodada C1); `HISTORICO/00_FITA_70-K-ADV-C1.md` idêntica à recebida na C1. **Limites da comparação:** confrontei somente com os meus congelados e com os registros de hashes das rodadas anteriores; nada além disso. Nesta rodada **não executei** Lean, Git, scripts recebidos ou rede — apenas leitura das cópias textuais e argumentação matemática. Fitas anteriores são registro histórico, não executadas.

## 1 · As duas direções de F2 em `k = 0` — a afirmação da C1 era FALSA; substituída

**O que a C1 dizia (ponto 2(a)):** "o bicondicional de F2 em `k = 0` seria trivialmente válido (a restrição `hk : 1 ≤ k` vem da estrutura indutiva da prova, não de uma falha do enunciado em `0`)". **Testada contra o próprio exemplo da C1, a afirmação falha.** Escrevo `Aₖ := (Tᵏx = Tᵏy)` e `B := (Tx = Ty)` e separo as direções em `k = 0`:

- **`A₀ → B`:** `A₀` é `T⁰x = T⁰y`, ou seja **`x = y`**; logo `A₀ → B` é **congruência** — vale sempre, para todo `T`.
- **`B → A₀`:** `Tx = Ty ⟹ x = y` — exigir a volta para todo par é exigir **injetividade de `T`**. Quando `T` tem núcleo não trivial, a volta **falha**: há pares com `B` verdadeiro e `A₀` falso, e o bicondicional `A₀ ↔ B` é **falso**.

**Teste no exemplo da própria C1** (`T = diag(1,0)` em `ℝ²`, `x = e₂`, `y = 0`): `A₀` ⟺ `e₂ = 0` — **falso**; `B` ⟺ `0 = 0` — **verdadeiro**; **`A₀ ↔ B` = FALSO**. Logo o bicondicional **não** é trivialmente válido em `k = 0`, e a restrição `hk : 1 ≤ k` de `pow_T_eq_iff'` (Plane:197–200, relida) é **semanticamente necessária**, não apenas estrutural. Registro também a distinção de índices pedida: o `n = 0` de `pow_T_eq_iff` (Plane:182–186) tem expoente `n + 1 = 1` — caso base trivial por `simp` — e **não** cobre o expoente `k = 0`, que `pow_T_eq_iff'` exclui via `⟨k − 1, by omega⟩`.

**Verificação no próprio `H` da Pedra 70 — sinais a `β = 0`, `x := J Xv`, `y := 0`** (todas as referências relidas nas cópias verificadas do meu transporte original):

- **`Xv`** (Bridge:52–53): `⟨X, faceLinks (p 0), 1, pos_p0, isLocal_X⟩`.
- **Norma de `x`:** `‖J Xv‖² = B μ0 X X` (`norm_J_sq`, Plane:40) `= ∫ X² dμ0 = 1` — `X` é leitura de plano (`plane_p0`, SignPhotograph:111) e `X² = 1` pontualmente; via `B_plane_right`. Logo **`‖x‖ = 1`, `x ≠ 0`**.
- **Média de `X`:** `mq (cls X) = ∫ X dμ0 = 0` (`mq_cls`, Quotient:237; `μ0_integral_X`, cancelamento de um elo). Daí **`PH x = ⟪ω,x⟫ • ω = mq (cls X) • ω = 0`** (`inner_ω_ι`, Hilbert:253–254; `PH_apply`, Hilbert:286).
- **`Tx`:** `T(J Xv) = ι (TnQ 1 (cls X))` (`T_ι`) `= ι (cls (TnV 1 Xv))` (`TnQ_cls`), com `(TnV 1 Xv).1 = Tn 1 X = Y` (`TnV_val`, `Tn_one_X`). **Transporte do quociente a `H` justificado:** `‖Tx‖² = Bq (cls Y) (cls Y)` (`norm_ι_sq`) `= B μ0 Y Y` (`Bq_cls`) `= E[Y·ΘY] = E[YZ] = 0` por cancelamento de um elo (faces `p 1` e `p (−1)` disjuntas — o achado da minha auditoria da 69); pela **definitude** do produto interno de `H`, **`Tx = 0`**. Consistente com `T_eq_PH_of_q_zero` (Hilbert:401; `q_zero`, CommonShare:114): a `β = 0`, `T = PH`, e de fato `Tx = 0 = PH x`.
- **`Ty`:** `T 0 = 0`.
- **Valores lógicos:** `A₀` ⟺ `x = 0` — **falso** (`‖x‖ = 1`); `B` ⟺ `0 = 0` — **verdadeiro**; **`A₀ ↔ B` = FALSO**. E F2 em `k ≥ 1` **se confirma** na mesma testemunha: `A₁` ⟺ `B` (ambos `0 = 0`), `A₂` ⟺ `T²x = 0 = T²y` ⟺ `B` ✓.

**Conclusão:** a testemunha **refuta** a extrapolação do bicondicional a `k = 0` — no concreto, na própria instância de sinais de C. F2 **não** se estende a `k = 0`: o seu conteúdo é "colisões não se atrasam" (morte exata da diferença já no primeiro passo), **distinto** de recuperar `x = y` de uma colisão em tempo positivo (injetividade — indisponível aqui: o núcleo de `T` contém `J Xv ≠ 0`). **Não extrapolo a `β > 0`:** em `β = 0` a não injetividade é maximal (`T = PH`); nada se afirma para `β` positivo.

**Texto substitutivo — ponto 2(a) da C1, parecer §6 e quadro §10 (linha do eixo 6):**

> Em `k = 0`: `A₀` é `x = y`; `A₀ → B` é congruência (sempre vale); `B → A₀` é injetividade de `T` e **falha** quando o núcleo é não trivial — testemunha concreta no `H` da Pedra 70, sinais a `β = 0`: `x = J Xv` (`‖x‖ = 1`, `PH x = 0`, `Tx = 0`) contra `y = 0`. Logo F2 **não** se estende a `k = 0`; a hipótese `hk : 1 ≤ k` de `pow_T_eq_iff'` é necessária ao enunciado, não mero artefato da indução. O `k = 0` está **corretamente excluído** em C.

**Impacto:** correção da C1 (que retificava o parecer); o parecer original já dizia "corretamente excluído" — agora com a justificativa correta. **Nenhum defeito em C:** C nunca enuncia o expoente `0`.

## 2 · Procedência e referências — REGISTROS CORRIGIDOS

**(a) Procedência dos três logs de `PROVAS/` (C1).** Os logs foram **recebidos** no pacote C1; a atribuição da execução à bancada da coordenação **não se sustenta no transporte** — a coordenação relata ter encontrado cópias idênticas na evidência congelada da auditoria Lean. Registro correto: **logs externos recebidos em C1, lidos sem reexecução; não atribuo execução própria nem a mim nem à coordenação.** Onde a C1 disse "sondas da coordenação executadas no ambiente dela", prevalece esta redação. O conteúdo dos logs permanece usado apenas como síntese externa confrontada com as fontes.

**(b) Desambiguação de "Photograph" (ponto 5(c) da C1).** `plane_p0` está em **`WilsonSignPhotograph.lean:111`** (e `pos_p0` em :115); `hr`, `ε`, `planeSupp`, `isLocal_hr` estão em **`WilsonReflectionPhotograph.lean:111, :117, :184, :250`** (`plane_planeSupp` em :187) — relidos e confirmados nas cópias verificadas. A minha linha "Photograph:111/117/184–187/250" misturava os dois arquivos; prevalece a atribuição arquivo a arquivo acima.

**(c) `tendsto_pow_T`.** Declaração em **Hilbert:387** (doc-comment em :386); o **uso** de `S67.q_lt_one` ocorre na **linha 392** (`have hq := … (S67.q_lt_one hR.hsmall)`). Onde a C1 escreveu "Hilbert:391–392", prevalece: declaração :387, uso :392. (Paralelo: `pow_T_eq_self_iff` declarado em :417, uso de `q_lt_one` em :423–424.)

## Declarações finais separadas

- **Juízo sobre C:** **inalterado — PASS NO ESCOPO.** Nenhum defeito identificado no candidato; `pow_T_eq_iff'` está corretamente enunciado com `k ≥ 1`.
- **Extensão a `k = 0`:** **refutada** — `B → A₀` é injetividade; falha com testemunha concreta no `H` dos sinais a `β = 0` (`J Xv` vs `0`).
- **As duas provas matemáticas externas de §9, no domínio enunciado:** **não afetadas** — (a) trata de `n ≥ 1` em `D = T − PH` (sem expoente `0`, sem F2); (b) trata de raio numérico e densidade (sem potências de `T` fora de `D`). Permanecem com os reparos da C1.

**HARD STOP em C.** Originais preservados; sem Lean, Git, scripts, rede, alteração de projeto, commit, push, PR, CI remoto, publicação, repasse ou Pedra 71.
