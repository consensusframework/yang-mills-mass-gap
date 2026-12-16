# ADENDO 64-QA1-A1 — Precisão do censo de testes e suporte efetivo dos eventos

**Data:** 2026-12-16, 19:17–19:25 UTC (fuso UTC em todos os horários).
**Autor:** a mesma QA1 que auditou a Pedra 64 — bancada Lean executável, modelo configurado `claude-fable-5-2`, sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`. Auditoria não cega (auditei as Pedras 60–64).
**Fita:** `00_FITA_64-QA1-A1.md` da raiz de `PEDRA64_PARA_QA1_A1.zip` (7.901.752 B, SHA-256 `100e87548127551ecfbf203602c44d5db2c3fd325ef043d9d9db5b43b60781cb`; CRC limpo; manifesto 13/13, cobertura exata, sem autoinclusão).
**Alvo congelado:** C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S = `509d79a3b75317bcdf9a197994815d8401d08571`.
**Natureza:** adendo ao `RELATORIO_64-QA1.md` (16.418 B, `25e3e6a7…d47f`). Não substitui nem reescreve o parecer, as matrizes ou o `QA1_64_evidence.zip`; os quatro originais permanecem byte-idênticos ao que entreguei. Não tive acesso ao parecer adversarial.
**Modalidade:** verificação documental + execução Lean na bancada isolada de C já verificada (HEAD = C, worktree limpo, manifesto `c376bbe9…1227`, 9/9 pins, Lean 4.15.0, 135 `.olean` do **meu** rebuild limpo de 18:19–18:34 UTC). O rebuild limpo **não** foi repetido, como a fita permite. A fita histórica em `BASE_ORIGINAL` não foi executada (só o hash do ZIP foi conferido: idêntico à entrada da 64-QA1).

## Resultado

**O veredito sobre C se mantém: PASS NO ESCOPO**, global e por eixo, sem achado bloqueante. Nenhuma divergência de identidade ou de mérito. As cinco precisões pedidas pela coordenação são **confirmadas**; três delas corrigem formulações minhas no parecer original (§4 abaixo).

## 1. Evidência original (conferida)

- `QA1_64_evidence.zip` 170.060 B `c7f9f994…e2c6`: manifesto interno 73/73; cópias internas dos três avulsos idênticas. Congelamento da primeira passagem: `PRELIMINARY_CONCLUSIONS_first_pass.md` = `cb219474…73d6` (18:44:08 UTC); todos os hashes registrados no congelamento, inclusive os das seis fontes finais u1–u6, ainda conferem com os arquivos do ZIP.
- `ENSAIOS/`: as cinco cópias começam com os bytes integrais da fonte final homônima (comparação dos primeiros *n* bytes: 5/5 idênticos) e só acrescentam texto ao final (218/137/210/198/1.848 B). São propostas posteriores da coordenação, não evidência original.

## 2. Censo dos testes próprios u1–u6 (precisão do §3 do parecer)

Contagem própria sobre as seis fontes **originais**, igual a `CONTAGEM.tsv` nas seis linhas:

| Fonte | `theorem` nomeados | `def` auxiliares | `example` anônimos | Certidões individuais originais | Sem certidão individual |
|---|---:|---:|---:|---:|---|
| u1_domain | 12 | 2 | 6 | 10 | `U1_per_untranslate`, `U1_lneg_box`; `v12`, `lneg` |
| u2_window | 13 | 1 | 6 | 12 | `U2_inBoxZ`; `l2` |
| u3_limit | 13 | 0 | 3 | 9 | `U3_b`, `U3_e32`, `U3_E14`, `U3_cauchySeq` |
| u4_functional | 6 | 0 | 5 | 6 | — |
| u5_squares | 13 | 0 | 5 | 10 | `U5_fZ_translate_own`, `U5_qSite_k`, `U5_pull_collide` |
| u6_events | 11 | 1 | 3 | 9 | `Bs3_ge_two`, `Bs3_local`; `Bs3` |
| **Total** | **68** | **4** | **28** | **56** | 12 teoremas + 4 definições |

Quatro conjuntos que não se misturam:
1. **Testes próprios u1–u6:** 68 teoremas nomeados + 4 definições + 28 exemplos anônimos (exemplos não têm nome e não recebem certidão; sua elaboração sem erro é a evidência). Certidões individuais na primeira passagem: **56**.
2. **Sonda externa u0:** 175 certidões e 175 `#check` dos nomes **do candidato** — não são testes meus de conteúdo.
3. **Testes do construtor reexecutados** (API 36 + 8, sonda 227, 17 inspeções): não contam como testes próprios.
4. **Rebuild do projeto:** 853 saídas; **0 avisos nos cinco módulos novos**.

Nomes mencionados e dependências transitivas não são impressão individual: na primeira passagem, 12 teoremas e 4 definições estavam cobertos só indiretamente.

**Avisos dos ensaios externos (conjunto distinto do rebuild):** 3/0/1/0/2/0, confirmados nos logs originais — u1: três `unusedVariables` (`U`, `U`, `V`, linhas 60–61, em `U1_isLocal_Tf`); u3: um `unusedVariables` (`hC₀`, em `U3_M0`); u5: dois `unusedSectionVars` (`U5_corr`, `U5_k_eq_L`). São avisos dos **meus** arquivos, não de C.

## 3. Complementos executados neste adendo

**3.1 Resgate das 16 certidões** (comandos propostos pela coordenação; executados por mim; tentativa 1, arquivos como entregues, sem correção). As cinco cópias compilaram como unidades externas independentes, rc 0, 0 erros; avisos 3/0/1/2/0, iguais aos originais. Em cada log novo, o log original é prefixo exato e as saídas antigas se repetem com mesmo nome, lista e ordem (50 repetições). **16 saídas novas**: 12 teoremas, todos no trio completo; 4 definições — `v12` e `Bs3` sem axiomas, `lneg` e `l2` com `{propext}`. Todas em subconjuntos de {propext, Classical.choice, Quot.sound}, conjunto vazio incluído; sem `sorryAx`. Com isso, 56 + 16 = **72 = 68 + 4** nomes antigos têm certidão individual (u4 já tinha 6 por 6 e não foi repetido).

**3.2 Suporte efetivo dos eventos** (proposta Lean de Can / coordenação, não compilada por ela; executada por mim; tentativa 1, sem correção, alvo não enfraquecido). `U6A1_no_common_events` e `U6A1_real_example` **fecham**: rc 0, 0 erros, 0 avisos; duas certidões separadas das 16, ambas no trio.
Conteúdo verificado: dado um conjunto mensurável `B ⊆ G` com `a ∈ B`, `b ∉ B`, os eventos `Eₙ = {U | U(ℓₙ) ∈ B}`, `ℓₙ = ((n,0,0,0), 0)`, são cada um local num singleton, e **não existe** `s` finito com `IsLocalEvent (Eₙ) s` para todo `n`: se `ℓₙ ∉ s`, as configurações `U ≡ a` e `V` (igual a `a` salvo `b` em `ℓₙ`) coincidem em `s` e respondem diferente. Exemplo concreto: `G = ℝ`, `B = {0}`, `a = 0`, `b = 1`.
Alcance: é um teste de **localidade**. A hipótese de separação é necessária — se `B` é vazio ou universal, o suporte vazio serve para todos os `Eₙ`. Não afirma disjunção da família, falha de aditividade, nem que um suporte comum seja necessário para qualquer método; `ℝ` entra só como espaço mensurável não trivial, sem alegação sobre uma lei de Gibbs nesse grupo. Nada entra no candidato.

**3.3 Complemento curto da QA1** (`complement_QA1/a1_precisions.lean`, escrito e executado por mim neste adendo; 1 tentativa, rc 0, 0 avisos, 4 certidões no trio):
- `A1_class_empty`: com `C₀ < 0` nenhum `IsLocal f s C` satisfaz `C ≤ C₀`.
- `A1_exists_M0_no_sign`: o enunciado do limiar uniforme **sem** o binder `0 ≤ C₀`, obtido a partir do `exists_M0` de C.
- `A1_const_beta_one`: `ω (const c) = c` em β = 1, só com `0 ≤ β`, `χ` mensurável, `|χ| ≤ 1`.
- `A1_k_zero_mean_exists`: em k = 0, `Aseq (fZ χ 0 · fZ χ 0)` converge a `ω` no regime.

## 4. Precisões ao parecer original (o texto original fica como está)

- **§3, frase "todos os teoremas próprios dependem só de subconjuntos do trio":** na primeira passagem isso estava impresso individualmente para 56 dos 68 teoremas; para os outros 12 (e as 4 definições) era inferência, não impressão. Fica confirmado por execução em 3.1. **Imprecisão minha.**
- **Eixo 6, `U6_no_common_support`:** o lema nega que um `Finset` contenha todas as **posições** `ℓₙ`; com `U6_cylinder_local` dá uma apresentação por singleton de cada evento. Isso, por si só, não nega outra apresentação comum dos **eventos**. A frase do parecer ("`∀ n, ∃ sₙ` não fornece a hipótese do teorema") estava justificada só no nível das posições; no nível dos eventos, e sob separação, passa a estar provada por 3.2. **Precisão aceita.**
- **D-3:** `U3_M0` **mantém** o binder `hC₀` na assinatura e o linter o marca como não usado; não é um enunciado sem a hipótese. Em C, `exists_M0` **usa** `hC₀`: entrega-o a `exists_R_of_pos64`. "Dispensável" deve ler-se: o enunciado continua verdadeiro sem ela, porque a classe é vazia para `C₀ < 0` (3.3). Não é defeito nem pedido de mudança.
- **D-1** já foi encaminhada separadamente ao construtor; **D-2** e **D-4** não pedem mudança de API.
- **L-2:** o regime `0 ≤ β ≤ 1/40000`, `χ` mensurável, `|χ| ≤ 1`, observável local numa caixa é **suficiente** para o teorema geral de convergência; não afirmei nem afirmo que seja necessário. Valores com hipóteses reduzidas existem: constantes não precisam de `hsmall` (3.3); o modelo de sinais é tratado em β = 0. **k = 0:** `cinf` da Pedra 63 recebe `hk : 1 ≤ k` como argumento e nada define em k = 0; `ω_fZ_corr` e a cota de decaimento exigem `k ≥ 1`. Isso é distinto da existência, na 64, das médias de observáveis locais em k = 0, que vale no regime (3.3) e, no modelo de sinais, dá variância 1.

## 5. Atribuição

| Item | Proposto por | Executado por |
|---|---|---|
| Parecer 64-QA1, u0–u6 originais, 56 certidões | QA1 (original) | QA1, 18:19–18:50 UTC |
| Lista `CONTAGEM.tsv`, comandos das 16 certidões | coordenação | QA1 (este adendo) |
| `U6A1_no_common_events`, `U6A1_real_example` | Can / coordenação, sem execução prévia | QA1 (este adendo) |
| `a1_precisions.lean` (4 teoremas) | QA1 (complemento) | QA1 (este adendo) |

## 6. Limitações

Rebuild limpo não repetido (usados os `.olean` do meu rebuild da 64-QA1, identificados por SHA-256 em `environment_A1.txt`); assinatura do commit segue não autenticada; as 70 declarações "apenas lidas" do parecer original continuam assim — este adendo não altera a matriz de declarações.

## 7. Estado final

Worktree limpo em C, manifesto inalterado; originais preservados; nenhum commit, push, PR, CI remoto, tag ou publicação; nenhum contato com outros revisores; Pedra 65 não iniciada. **HARD STOP.** Retorno só para Ju.
