# ADENDO 66-QA1-A1 — respostas à coordenação e controle da fronteira do bloco em L = 4

**Para:** Ju (somente). **De:** a mesma instância auditora da 66-QA1 (modelo configurado `claude-fable-5-2`).
**Objeto:** C = `74a4ed7325f6dee9fdf504b55064fd99360def15`, pai S = `eb0a3d86b65997e0971ceb4255003e9e7c29ba49`.
**Natureza:** adendo posterior às duas passagens, com perguntas da coordenação. Não pertence à fase independente e não a substitui.

**Veredito sobre C: mantido — PASS NO ESCOPO.** Nenhum ponto deste adendo toca um enunciado ou uma prova de C. As correções são todas de textos meus (relatório, comentários de teste, mensagem de entrega). A matriz de declarações permanece 9/125/138.

## 0. Custódia

- Transporte `PEDRA66_PARA_QA1_A1.zip`: 10.911.955 B, SHA-256 `4b2758c0075f8ccc3578ea5ba7661bd9b9b3b79879b8548470d5f698a26af9b3`; 9 arquivos, CRC limpo; manifesto 8/8, cobertura exata, sem autoinclusão.
- Transporte anterior: 18/18, CRC limpo, igual byte a byte ao que recebi.
- Originais da QA1: ZIP 131/131; os três avulsos idênticos às cópias internas; os quatro iguais ao que entreguei.
- Manifesto da primeira passagem: 103 entradas; 102 conferem no ZIP final e a 103ª confere com `66_QA1_TEST_MATRIX_first_pass_frozen.tsv`, como a fita indica.
- Nada foi regenerado nem substituído. O candidato na minha bancada continua em C, árvore limpa, 146 oleans do meu build.

## 1. Erros e imprecisões aceitos (resumo)

| # | Onde | O que estava errado | Impacto |
|---|---|---|---|
| E-1 | Relatório, linha 6 | "Seis observações/imprecisões": são **3 D + 5 O = 8** | nenhum no mérito |
| E-2 | Relatório §3, mensagem de entrega, `test_matrix_counts.txt` | "27 definições": são **26 `def` + 1 `abbrev`** (`S3`) | nenhum |
| E-3 | `tests/v5_blocks.lean:82` e matriz de testes, linhas 98–104 | "2d + 3 = 5 is needed": **não provado e falso neste exemplo** — L = 4 basta para a injetividade em `FΛ blk` | redação de teste; conclusão do eixo 5 mantida |
| E-4 | `tests/v3_onelink.lean:97–98` e matriz de testes, linhas 61–63 | "a Code … is needed only to have a measure … at all": são rotas **suficientes**, não necessidade | redação de teste |
| E-5 | Relatório §3, eixo 5, última frase | "Não é produto de núcleos de um elo, nem amostragem elo a elo repetida": só vale como descrição da **definição**; não provei desigualdade de leis | alcance de afirmação |

Os originais ficam como estão; estas linhas são a errata.

## 2. Resposta por ponto

### Ponto 1 — contagens e mensagem de entrega: ACEITO

- **D e O.** São três itens D (D-1, D-2, D-3) e cinco O (O-1 a O-5). A linha 6 do relatório está errada; a §8 está certa.
- **Itens próprios.** Na matriz congelada: 164 linhas em dez arquivos = **111 `theorem` + 26 `def` + 1 `abbrev` + 26 `example`**. Meu contador somava o `abbrev` aos `def`.
- **Certidões.** Os **138 nomeados** têm `#print axioms` individual, todos em subconjuntos do trio. Os **26 exemplos são anônimos**: elaboraram sem erro, mas não há constante individual a certificar. A frase "cada um com certidão individual" da minha mensagem cobria só os nomeados.
- **Três coisas que a mensagem misturava:**
  - `v0_certificates` não é teste: é o externo próprio com `#print axioms` e `#check @` dos **272 nomes** de C. Fica fora dos 164.
  - As **quatro linhas de reprodução** (Tests, Sonda, Pontes original, Pontes efetiva) foram acrescentadas depois do congelamento e não são testes próprios. A matriz final tem 168 linhas de dados; a congelada, 164.
  - **Avisos.** No candidato: 114 blocos herdados e **zero nos seis módulos novos**. Nos meus arquivos externos há **20 avisos de linter** (13 variável não usada, 5 variável de seção não usada, 1 tática que não faz nada, 1 tática nunca executada), em `v2` (4), `v3` (2), `v4` (3), `v5` (1), `v7` (1) e `v7b` (9, esperados nos `fail_if_success`). São dos testes, não de C.

**Mensagem de entrega corrigida** (substitui o trecho correspondente; o relatório é preservado):
> Testes próprios: 164 itens em dez arquivos — 111 teoremas, 26 definições, 1 abreviação e 26 exemplos. Os 138 itens nomeados têm certidão individual no trio; os 26 exemplos elaboraram, sem constante a certificar. À parte: o externo `v0` (272 nomes de C) e quatro registros de reprodução dos controles da coordenação, posteriores ao congelamento. Achados: nenhum defeito, três imprecisões documentais (D-1 a D-3) e cinco observações (O-1 a O-5). Zero avisos nos seis módulos de C; 20 avisos de linter nos meus testes externos.

### Ponto 2 — atribuição da modalidade: CONFERIDO, 9/125/138 MANTIDO

- **Recontagem sobre a matriz original:** 9 rederivadas, 125 aplicadas, 138 lidas. Das 125, **111 pelo rastreador** e **14 só pelo texto de exemplos**, como a coordenação contou.
- **Os 14, um a um** (`point2_examples.txt`): todos têm aplicação positiva — o nome é o termo de prova de um `example` que elaborou.
  - `Hloc_depends` (v1:107), `per_updF_eq` (v2:61), `measurePreserving_updF` (v2:99), `integral_muInf_eq_integral_K` (v3:106), `converge` (v3:109), `duck_at_regime_edge` (v4:76), `K_ind_update_far` (v4:110), `ker_isProbabilityMeasure` (v6:24), `integral_ker` (v6:28), `measurable_fillOut` (v7:34), `measurable_restOut` (v7:35), `ker_inter_ext` (v7:72), `extσ_le` (v7b:25), `P_P_of_subset` (v8:59).
- **`ker_inter_ext`.** A aplicação positiva está em `v7_exterior.lean:70–72`, com E exterior explícito. A ocorrência em `v7b:22` é negativa (`fail_if_success`) e a de `v7:110` é `#check`; nenhuma das duas sustentaria "aplicada" sozinha. Sete dos 14 têm também um `#check`, que não conta.
- **Limite do método dos exemplos.** O gerador casa nomes no texto do bloco do exemplo; não distingue uso positivo de negativo. Nesta entrega não produziu falso positivo, mas é mais fraco que o rastreador.
- **O que o rastreador cobre sozinho.** Para cada constante nomeada dos meus testes, as constantes de `W66` alcançadas no fecho dos meus próprios resultados, somando **tipos e valores**. Consequências:
  - não vê exemplos (não ficam no ambiente);
  - não separa "aparece no enunciado" de "é usada na prova";
  - dos 111 rastreados, **71 são teoremas e 40 são definições, abreviações ou instâncias**. Para estes 40, "aplicada" pode significar apenas que o objeto figura num enunciado meu.
- **`converge` e `transfer`.** `converge`: aplicado, por exemplo (v3:108–109). `transfer`: **lido**; só aparece num comentário meu. A frase do relatório "`converge`/`transfer` aplicado e lido" deve ser lida assim, um e outro.
- **Exemplo de `lam`.** O exemplo de v3:102–103 obtém a identidade em `lam` por `V3_D_own` com `hasLocalLaw_lam_of_code` (da 65). **Não** aplica `integral_lam_eq_integral_K`, que está corretamente como "lida" na matriz. A via `muInf` aplica o teorema do candidato diretamente.
- **Deltas:** nenhum. A matriz não foi tocada.

### Ponto 3 — V5: suficiência e necessidade: ACEITO

- **Conferência pela definição.** `blk` da sonda é idêntico ao meu. `FΛ blk` tem 12 faces. As imagens por `toTorus` são **11 em L = 3, 12 em L = 4, 12 em L = 5** (sonda Lean, seção 3; confere com a contagem da coordenação). A única colisão em L = 3 é entre as bases −2 e 1.
- **O que meu teste mostrou e o que não mostrou.** `V5_threshold` e `V5_not_injOn_3` mostram que a injetividade em `FΛ` **falha em L = 3**. Isso não exclui L = 4, e de fato em L = 4 ela vale. O comentário "2d + 3 = 5 is needed" está errado.
- **Redação substitutiva** (v5:81–82 e linhas 98–104 da matriz de testes):
  > (d) DOIS LIMIARES. Um bloco na caixa d = 1, no toro L = 3 = 2d + 1: duas faces distintas do bloco têm a mesma imagem (bases −2 e 1), logo `toTorus 3` não é injetiva em `FΛ blk`. A hipótese do candidato, `2(d+1)+1 ≤ L` (aqui L ≥ 5), é **suficiente**. Para este bloco a injetividade já vale em L = 4. Nenhuma afirmação de limiar mínimo.
- **Alcance.** A hipótese do teorema de C é suficiente; C diz "the threshold is 2d + 3, not 2d + 1", o que é verdadeiro como hipótese adotada e não alega otimalidade. Não faço alegação de otimalidade geral, nem a favor nem contra.
- **Quatro coisas separadas:**
  1. **Injetividade em `FΛ`** (`toTorus_injOn_FΛ`, hipótese `2(d+1)+1 ≤ L`). Para `blk`: falha em 3, vale em 4 (sonda) e em 5 (teorema e sonda).
  2. **Injetividade nos elos** (`qLink_injOn_box`, `per_updF_eq`, hipótese `2d+1 ≤ L`). Para a caixa d = 1 vale já em L = 3. É outro limiar, para outra coisa.
  3. **Identidade de incrementos** (`wilsonAction_updF_sub`, hipótese `2(d+1)+1 ≤ L`). Em L = 4 o teorema de C não se aplica a d = 1. A sonda prova só a injetividade; **não provei** que a identidade de incrementos vale em L = 4, nem que falha em L = 3. Fica não estabelecido.
  4. **Passagem ao limite.** As identidades na rede infinita usam L arbitrariamente grande; qualquer limiar finito suficiente serve. A folga entre 2d+2 e 2d+3 não afeta nenhum enunciado de C sobre a medida limite.

### Ponto 4 — hipóteses e leitura de V3/V5: ACEITO

- **O que basta.** Para uma μ dada, `Regime β χ` e `HasLocalLaw μm β χ μ` bastam às identidades da 66, junto com as instâncias de cada enunciado (grupo, mensurabilidade das operações, medida base de probabilidade), a mensurabilidade/localidade da função e a injetividade da família onde pedida.
- **De onde vem a lei local.** Para `lam`, de `Cover`, por exemplo via `Code G` (`hasLocalLaw_lam_of_code`). Para `muInf`, pela via boreliana padrão (`hasLocalLaw_muInf`).
- **"needed … at all".** Retiro a palavra. `Code` e `StandardBorelSpace` são **hipóteses suficientes de duas rotas** de existência. Não demonstrei, e C não afirma, que um código seja necessário para existir uma medida com a lei local. Redação substitutiva (v3:97–98 e linhas 61–63 da matriz de testes):
  > (e) HIPÓTESES. As identidades usam `Regime` e `HasLocalLaw` para a μ dada. `Code G` e `StandardBorelSpace G` aparecem só como rotas suficientes para obter, na 65, uma medida com a lei local; nada aqui diz que sejam necessárias.
- **`V5_not_product`.** O teorema compara **pesos não normalizados** (`bW·bW` contra `bΛ`) numa configuração do modelo de sinais, para β > 0. O que ele sustenta: a energia do bloco conta a face comum uma vez. O que ele **não** prova:
  - que a lei normalizada `ker two U` deixe de ser produto de duas leis de um elo;
  - que `KΛ two` difira de alguma composição de `K (two 0)` e `K (two 1)`, em qualquer ordem;
  - qualquer coisa sobre dinâmica sequencial.
- **β = 0.** Em β = 0 os pesos coincidem (`V5_product_at_zero`). Não provei, e não afirmo, nem igualdade nem desigualdade entre o núcleo conjunto e reposições sucessivas em β = 0.
- **Frase do relatório (E-5).** "Não é produto de núcleos de um elo, nem amostragem elo a elo repetida" deve ser lida como: **a definição** de `ker`/`KΛ` é por uma densidade conjunta contra a medida produto de base, e C não a constrói por composição de núcleos de um elo. É descrição de definição, lida no fonte; não é teorema de não fatoração.

### Ponto 5 — V9: alcance CONFIRMADO

- **Geometria.** Os dois elos perpendiculares específicos de `two`; as seis faces do primeiro elo mantidas; os outros 17 vizinhos em +1; só o segundo elo muda de sinal.
- **Duas comparações distintas:**
  - **valores do núcleo** (pontual, sem medida): `pK β 12` e `pK β 8`, com `pK β 8 < pK β 12` para **todo β > 0** (`V9_pointwise`, `V9_strict`);
  - **quocientes sob lei local**: para toda μ com `HasLocalLaw` e **0 < β ≤ 1/40000**, as frequências condicionais nos dois cilindros de massa positiva são `pK β 8` e `pK β 12` (`V9_cylinders`, `V9_first_beat`).
- **Em zero:** igualdade, 1/2 e 1/2, nos dois sentidos (`V9_zero`, `V9_silent_at_zero`).
- **Estatuto.** Resultado da QA1, em teste privado, fora de C. Nenhuma inferência sobre os 18 vizinhos individualmente, sobre tempo, mistura ou unicidade de Gibbs.

## 3. Controle pontual de L = 4 — sonda EXECUTADA e FECHADA

- **Fonte:** `ENSAIO/V5_A1.lean`, compilado **sem nenhuma alteração** (SHA-256 `b0941036…e83e`), em pasta privada, contra os meus oleans de C já auditados. Sem reconstrução, sem remoto, sem tocar o projeto.
- **Resultado:** primeira tentativa, **rc = 0, 0 erros, 0 avisos, 0 `sorryAx`**, 123 s.

| Declaração | Enunciado | Axiomas |
|---|---|---|
| `blk` | os dois elos `((−1,0,0,0),1)` e `((1,0,0,0),1)` | `propext` |
| `card_base` | `(FΛ blk).card = 12` | trio |
| `card_three` | imagem por `toTorus 3` tem 11 elementos | trio |
| `card_four` | imagem por `toTorus 4` tem 12 elementos | trio |
| `card_five` | imagem por `toTorus 5` tem 12 elementos | trio |
| `injective_four` | `Set.InjOn (toTorus 4) (FΛ blk)` | trio |

- **Higiene da sonda:** sem `sorry`, `admit`, `native_decide`, axioma novo ou `set_option`; as cinco contagens são por `decide`.
- **Controle de coordenadas** (`bloco_v5.py`, lido antes de executar; enumeração pura): rc = 0; `blk` 12 faces e 11/12/12 imagens, colisão única `((−2,0,0,0),0,1)` com `((1,0,0,0),0,1)`. Para a caixa d = 1 inteira o script dá 810 faces e 486/810/810 imagens. Este segundo dado é só do Python: **não o verifiquei em Lean**.
- **Alcance.** Um bloco, d = 1, três valores de L. Mostra que para este bloco a injetividade em `FΛ` vale em L = 4, abaixo da hipótese de C. Não é enunciado geral sobre o limiar, e não trata da identidade de incrementos.

## 4. Limites deste adendo

- Não refiz a auditoria nem recompilei C; usei os oleans do meu build de 19/12.
- A sonda é da coordenação; eu a executei e li, não a escrevi. Não é teste próprio da fase independente.
- Os itens "não estabelecido" do ponto 3 (incrementos em L = 3 e L = 4) e do ponto 4 (fatoração ou não das leis normalizadas, β = 0) ficam abertos; a fita pede que não se inicie investigação geral.

## 5. Entregáveis

`ADENDO_66-QA1-A1.md` e `QA1_66_A1_evidence.zip` (fonte da sonda, comando, ambiente, log bruto, resumo, saída do controle Python, conferência do ponto 2, custódia, cópia do adendo; manifesto `SHA256SUMS_66-QA1-A1.txt`, cobertura exata, sem autoinclusão). Bytes e SHA-256 na mensagem de entrega.

**HARD STOP.** C e os originais não foram editados; nenhuma matriz foi regenerada. Sem commit, push, PR, CI, tag, Release ou Zenodo; sem circulação entre revisores; Pedra 67 não iniciada. Devolvido apenas a Ju.
