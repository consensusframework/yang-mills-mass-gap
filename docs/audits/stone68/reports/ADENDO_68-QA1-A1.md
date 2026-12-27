# ADENDO 68-QA1-A1 — retorno do autor sobre o RELATÓRIO 68-QA1

**Autor do original:** Claude (QA1 independente) · **Sessão:** `session_01KpRqfAYRvBbhSFLQNwVLmV` · **Modelo configurado declarado pelo ambiente:** `claude-fable-5-2` · **Data UTC:** 2026-12-27 · **Objeto:** C = `29824ba7a89556405d2552a4c08366db3eb4be35`, pai S67 = `cd862831c98d5bbab8413d2bd6f0c389a2825700`.

## Veredito deste adendo

Aceito os três pontos. O veredito do relatório **não muda: PASS NO ESCOPO**, global e por eixo. O que muda é a redação: quatro frases minhas diziam mais do que os testes sustentam, uma observação (O-3) cai, e um limite que declarei ("não testável") estava mal formulado.

Nenhuma das correções toca um enunciado de C. Todas são sobre o que **eu** afirmei.

## Custódia e método

- Transporte `PEDRA68_PARA_QA1_A1.zip`: 434.068 B, SHA-256 `4f8c0e39630c1aa8d8eb00cc6092a6156c1cfc172088172553bf417de1b7e0ef`; extraído em área vazia; CRC limpo; 7 entradas, sem caminhos inseguros nem links.
- `SHA256SUMS.txt`: 6/6, cobertura exata exceto o próprio manifesto.
- Identidade dos originais: os quatro arquivos de `material/` são idênticos byte a byte aos que entreguei (`53982fd1…`, `c46f918c…`, `611ec0fc…`, `0751e729…`); `WilsonReflectionTransport.lean` é idêntico ao blob de C. O manifesto interno do meu ZIP confere 144/144.
- Só leitura documental e contas próprias. Não compilei nada, não repeti build, não executei script arquivado, não editei C, matrizes nem originais. Onde um argumento abaixo é conta à mão e não Lean, está dito.

Esta resposta não é cega: sou o autor do relatório e respondo a uma leitura da coordenação.

## Ponto 1 — "exatamente sob as três simetrias" e "cada hipótese … contraexemplo"

**Aceito.** As duas frases estão no resumo inicial do relatório (linha 9) e a contagem "19 controles negativos" nas linhas 7 e 48.

### O que está de fato estabelecido

**Suficiência para o transporte de KΛ.** `KΛ_reflect` de C prova que as três simetrias, mais a injetividade do bloco, bastam para `KΛ (ρ∘b) (Θf) U = KΛ b f (θU)`, para todo f e todo U. Eu a rederivei das peças em `W2_KΛ_reflect_own`. É só isso que há sobre KΛ: suficiência.

**Necessidade, mas para outra identidade.** `W2_char_hyps_necessary` parte da igualdade **universal e pontual** `∀ a b c d, χ(a⁻¹dcb⁻¹) = χ(abc⁻¹d⁻¹)` (a conclusão de `reflected_char`) e dela tira que χ é de classe e invariante por inversão. É a recíproca de `reflected_char`. Não é uma afirmação sobre KΛ, nem sobre um núcleo com β, lei e bloco fixados.

**Necessidade da invariância da lei, mas para P.** `W2_reflect_iff_inv` mostra que, para **um** elo temporal e uma leitura φ desse elo, o transporte de P equivale a ∫φ(u⁻¹) = ∫φ(u). `W2_inv_needed` é o contraexemplo compilado: massa pontual em a ≠ a⁻¹ no grupo ℤ multiplicativo. Ele ataca P, o sorteio sem peso, não KΛ.

**Não implicação.** `W2_regime_no_symmetry` exibe um χ no regime que não é de classe nem simétrico. Mostra que `Regime` não fornece as hipóteses. **Não** mostra que `KΛ_reflect` falhe para esse χ: isso não foi compilado.

### Casos degenerados, onde as hipóteses não são necessárias

- **Bloco vazio.** O núcleo é a identidade e o transporte vale sem hipótese alguma sobre β, χ ou a lei. Compilado (`W2_KΛ_isEmpty` e o exemplo que o segue).
- **β = 0.** O peso é 1, logo KΛ coincide com P e as duas hipóteses sobre χ ficam sem função; resta a invariância da lei. Conta à mão, não compilada.
- **Grupos com g⁻¹ = g** (como ℤˣ) ou abelianos: parte das hipóteses é automática.

Por conta à mão, `W2_inv_needed` se transporta a KΛ em β = 0 com bloco de um elo (por `KΛ_one_eq` e `K_beta_zero` da base). Não compilei essa composição e não a conto como resultado.

Portanto **não há, e eu não devia ter sugerido, uma equivalência geral** entre as três simetrias e o transporte de um núcleo fixado.

### Quais contraexemplos foram compilados

Os 19 itens rotulados "controle negativo" na matriz de testes foram marcados por um padrão no **nome** do teorema. Relidos um a um, só seis retiram uma hipótese de um enunciado de C e exibem a falha (quatro completos, dois com ressalva):

| Teste | Enunciado de C | Hipótese retirada | Alcance |
|---|---|---|---|
| `W1_adm_needed` | `faceLinks_ρP` | `Adm` | completo |
| `W2_inv_needed` | `P_reflect` | invariância da lei por inversão | completo, para P |
| `W3_pos_needed` | `Kp_sub_hr_le` | `Pos s` | completo (localidade, ¬Pos e falha no mesmo enunciado) |
| `W4_pos_needed` com `W4_not_pos` | `B_self_nonneg` | `Pos s` | com ressalva: valor −2 e ¬Pos compilados; a localidade de Y − Z não está no enunciado |
| `W6_sep_needed` | `cov_le` | separação | completo, com C = 1, \|s\| = 4, r = 1, β = 0 |
| `W1_Theta_moves` | `Θ_of_plane` | `Plane` | com ressalva: Θf ≠ f num ponto; não construí o `IsLocal` |

Os outros 13 são de outra natureza: testemunhas e discriminadores (`W1_theta_not_naive`, `W1_group_witness`, `W1_config_witness`, `W4_cross_negative`, `W4_not_factor`, `W6_H_not_orth`, `W7_F_not_ae_zero`, `W7_not_independent`, `W9_not_independent`), uma não implicação (`W2_regime_no_symmetry`), um auxiliar (`W4_not_pos`), e dois teoremas gerais de impossibilidade (`W1_no_cross`, `W6_sep_plane_fails`).

**Não** têm contraexemplo compilado: a injetividade do bloco; a pequenez de β; `HasLocalLaw`; as hipóteses de mensurabilidade; e as três simetrias em `B_symm`, `B_self_nonneg` e no próprio `KΛ_reflect`.

### Texto substitutivo

Linha 9, em lugar de "a regra do bloco atravessa o espelho exatamente sob as três simetrias declaradas":

> a regra do bloco atravessa o espelho quando valem as três simetrias declaradas (elas bastam; não testei se cada uma é necessária para o núcleo)

Linha 9, em lugar de "Cada hipótese que testei é realmente necessária: sem ela, exibi um contraexemplo em Lean":

> Em cinco casos exibi em Lean a falha do enunciado quando a hipótese é retirada (`Adm` em `faceLinks_ρP`; invariância da lei em `P_reflect`; `Pos` em `Kp_sub_hr_le` e em `B_self_nonneg`; separação em `cov_le`), e mostrei que as duas hipóteses sobre χ são a recíproca exata da identidade da palavra refletida. As demais hipóteses não foram atacadas.

Linhas 7 e 48, em lugar de "19 controles negativos" como "tentativas de quebrar … tirando uma hipótese de cada vez":

> 19 itens de controle, dos quais 6 retiram uma hipótese de um enunciado de C (4 completos, 2 com ressalva) e 13 são testemunhas, discriminadores ou impossibilidades gerais

**Impacto no veredito:** nenhum. O Eixo 2 afirma suficiência, e isso está provado e rederivado.

## Ponto 2 — W9: eventos, leituras e o sentido de "independência"

**Aceito.**

### Os objetos concretos

Tudo no modelo dos sinais, grupo ℤˣ, β = 0, medida μ0 da Pedra 65. As leituras são de três plaquetas espaciais nas direções 1 e 2, com base em (j,0,0,0):

- X lê a face em t = 0, no plano;
- Y lê a face em t = 1; Z lê a face em t = −1;
- F = (1 + X)·Y e ΘF = (1 + X)·Z.

Os eventos são E = {F = 0} e E′ = {ΘF = 0}. O que compilei: E = E′ = {X = −1} como conjuntos; μ0(E) = 1/2; μ0(E ∩ E′) = 1/2; produto 1/4. Nada além dessas leituras e desses eventos.

### Três afirmações que eu misturei

**E[F·ΘF] = 0.** É `B μ0 F F = 0`: o segundo momento misto, sem centrar. Reprovado por outro elo (`W7_BFF_other_link`).

**Covariância nula.** Exige as médias: Cov = E[F·ΘF] − E[F]·E[ΘF]. Basta que **uma** delas seja zero. Compilei E[F] = 0 (`W7_F_mean_other_link`), e é só isso que `W7_uncorrelated` usa. Que E[ΘF] = 0 é o `Foto.integral_ΘF` de C, que na minha matriz está como "lida": não o apliquei, e não é preciso.

**Independência.** Aqui minha redação estava solta. F lê as faces de t = 0 e t = 1; ΘF lê as de t = 0 e t = −1. São leituras das duas metades **fechadas**, que **compartilham o plano**, e as duas contêm o mesmo fator (1 + X). Logo:

- E e E′ não são independentes pela razão mais simples possível: são o mesmo evento, de probabilidade 1/2, e um evento só é independente de si mesmo com probabilidade 0 ou 1.
- `W7_not_independent` (8 contra 4) tem a mesma origem: F² = (ΘF)² = 2 + 2X, a mesma função do plano.

Toda a dependência que exibi passa pela leitura X do plano compartilhado. **Nada disso diz respeito aos lados estritos**, e não infiro nada sobre eles. O que há compilado envolvendo só Y e Z é `W4_YZ` (E[YZ] = 0) e `W6_cov_Y_zero`; não compilei independência entre leituras estritamente positivas e estritamente negativas, nem independência condicional dado o plano.

### Texto substitutivo

Linha 13, em lugar de "e portanto não são independentes (1/2 contra 1/4), embora B(F,F) = 0":

> como é o mesmo evento, com probabilidade 1/2, a interseção vale 1/2 contra 1/4 do produto; isso convive com E[F·ΘF] = 0

Linha 131, em lugar do parágrafo "Escopo para a leitura do espelho":

> Escopo. E e E′ são eventos das leituras concretas F = (1+X)Y e ΘF = (1+X)Z no modelo dos sinais em β = 0, e ambos coincidem com o evento do plano {X = −1}. B(F,F) = 0 é E[F·ΘF] = 0; com E[F] = 0 dá covariância nula. A não independência mostrada é entre leituras das duas metades **fechadas**, que compartilham o plano, e passa inteira pela leitura X. Nada se afirma sobre os lados estritos, nem para β > 0 ou outros grupos.

Linha 109, acrescentar ao fim: "(os dois quadrados são a mesma função do plano, 2 + 2X)".

**Impacto no veredito:** nenhum. Os valores compilados ficam; muda a leitura que eu dava a eles.

## Ponto 3 — contagens, exemplos, `updF` e `T5_A_zero`

### Contagem

**Confirmo 26 / 117 / 10 / 122 = 275**, recontando a matriz entregue. Por espécie: teoremas 26 rederivados, 88 aplicados, 1 só no tipo, 121 lidos; definições e instâncias 29 aplicadas, 9 só no tipo, 1 lida.

Entre a matriz congelada (26 / 120 / 7 / 122) e a final diferem **3 linhas e 6 células**: em `Plane`, `θ` e `Foto.H` mudam a modalidade **e** a referência. O relatório (linha 189) dizia só "reclassifiquei três definições"; o arquivo `decl_matrix_final_delta.txt` já trazia as duas referências, mas não o total de células.

Texto substitutivo para a linha 189: "… reclassifiquei três definições (`Plane`, `θ`, `Foto.H`): em cada uma mudam a modalidade e a referência, 3 linhas e 6 células; as outras 272 linhas são idênticas."

### Tratamento dos exemplos

Há 15 exemplos anônimos meus (5 no eixo 1, 1 no eixo 2, 9 no eixo 8). Um exemplo não tem nome, logo não tem `#print axioms`: prova apenas que o termo elabora. Na matriz de testes eles são contados à parte (16 linhas, com a linha dos quatro exemplos da coordenação).

Na matriz de declarações:

- O corpo de um exemplo conta como "aplicada". **Quatro teoremas são "aplicados" só por isso**: `ρ_ρ`, `θ_θ`, `ρP_ρP` e `z_eq_zero_iff`. É evidência mais fraca que o uso num resultado nomeado.
- A assinatura de um exemplo contaria como "só no tipo" para definições. Nenhuma classificação final depende disso.
- Os nove exemplos do eixo 8 não geram modalidade. As três instâncias `scoped` são "aplicadas" por resultados nomeados (`W8_polish_UG`, `W8_polish_matrix`, `W8_standardBorel`, e os testes do eixo 6 para a dos sinais).

Com um critério mais estrito, em que exemplo não conta, a leitura seria 26 / 113 / 10 / 126. Não altero a matriz; registro a alternativa.

### `updF` sem injetividade

**Aceito, e retiro a frase.** Escrevi "não é decidível em teste" (linha 68) e "não é testável" (linha 224). Misturei duas coisas.

**A definição com escolha.** `updF e U g x` vale `g (Classical.choose h)` quando existe índice com `e i = x`. Sem injetividade não se sabe **qual** dos índices colidentes é o escolhido. Isso impede calcular um valor concreto, e só isso.

**Garantias uniformes nos índices colidentes.** O que vale para qualquer índice da fibra continua demonstrável: o valor é `g j` para algum j com `e j = x`; e se g é constante na fibra, o valor é determinado. Um enunciado pode perfeitamente ser verdadeiro, e testável, sem injetividade.

**O caso de `θ_updF`.** Relendo o módulo de `material/`: a prova usa `hb` só para chamar `updF_apply_of_injective` nos dois lados. Por conta à mão, a hipótese parece dispensável. Os dois lados escolhem índice pelos predicados "ρ(b j) = ρ ℓ" e "b j = ℓ"; como ρ é injetiva, eles são equivalentes ponto a ponto, logo iguais como funções (extensionalidade), e então `Classical.choose` devolve o **mesmo** índice nos dois lados. A orientação lida por J nesse índice é a de ℓ. Isso daria `θ_updF` para todo bloco.

Estado desse argumento: **conta própria, não compilada** (a fita veda execução), dentro do trio de axiomas. Não o apresento como resultado. Se confirmado, a injetividade em `θ_updF` seria uma hipótese mais forte que o necessário, o que não torna falso nenhum enunciado de C. Não examinei se o mesmo vale adiante: `integral_mul_eq_integral_mul_KΛ`, da Pedra 66, também pede injetividade e pode precisar dela de fato.

Texto substitutivo para as linhas 68 e 224:

> Não ataquei a hipótese de injetividade do bloco. Sem ela `updF` escolhe um índice entre os colidentes, o que impede calcular valores, mas não impede provar o que vale uniformemente na fibra; não verifiquei em Lean se `θ_updF` depende dela.

### `T5_A_zero`

**É auxiliar geométrico.** O enunciado é `A 0 s = ∅`, provado por `simp [A, inside_zero]`: diz que com raio zero o bloco positivo é vazio. Não aplica `Kp_sub_hr_le` nem nenhuma estimativa.

O adendo do construtor estava certo ao listar **cinco** casos T5 que exercitam a estimativa. A contagem completa dos nomes `T5_…` é 8: cinco aplicações da estimativa C, um auxiliar geométrico e duas aplicações de E2.

**Retiro a observação O-3** (linha 203). Não era um detalhe de contagem do construtor; foi leitura minha apressada.

**Impacto no veredito:** nenhum.

## Quadro das correções

| Local no relatório | Natureza | Estado |
|---|---|---|
| l. 9, "exatamente sob as três simetrias" | afirmação mais forte que a prova | substituída |
| l. 9, "cada hipótese … contraexemplo" | generalização indevida | substituída |
| l. 7 e 48, "19 controles negativos" | rótulo por nome, não por natureza | delimitada: 6 + 13 |
| l. 13, 109 e 131, independência | sentido não delimitado | substituída |
| l. 189, errata da matriz | incompleta | completada: 3 linhas, 6 células |
| l. 68 e 224, "não testável" | limite mal formulado | retirada e substituída |
| l. 203, O-3 | erro de leitura meu | retirada |

Ficam como estão: D-1, O-1, O-2, os números de custódia, rebuild, censo, certidões e controles, e o veredito por eixo e global.

**HARD STOP.** Sem remoto, commit, comunicação externa, integração, publicação ou Pedra 69. Devolvo só à Ju.
