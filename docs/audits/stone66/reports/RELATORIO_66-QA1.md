# RELATÓRIO 66-QA1 — Auditoria independente da Pedra 66 (regra de Wilson na rede inteira: elo, bloco, núcleo e identidade DLR)

**Para:** Ju (somente). **De:** QA1, instância auditora com bancada Lean própria.
**Fita:** `00_FITA_66-QA1.md` (raiz do transporte; as fitas aninhadas são históricas e não foram tratadas como autoridade).
**Candidato:** C = `74a4ed7325f6dee9fdf504b55064fd99360def15`, pai único S = `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (Versão 65).
**Veredito global: PASS NO ESCOPO.** Nenhum defeito encontrado. Seis observações/imprecisões documentais e os limites do modelo estão listados na seção 8.

## 0. Declarações

- **Modelo e ambiente.** Modelo configurado nesta sessão: `claude-fable-5-2`. Linux x86_64, 2 CPUs, 7 GiB; Lean 4.15.0 (`11651562caae`), Lake 5.0.0; manifesto `c376bbe9…1227` idêntico antes e depois; nove revisões de dependência conferidas contra o manifesto. Sem `lake update`, sem cache de artefatos do projeto, sem oleans do construtor, sem remoto configurado.
- **Acesso prévio.** Auditei as Pedras 60–65 e seus adendos nesta mesma sessão; conheço a API da 65 e o meu próprio pacote QA1-65, que a fita usa como referência de avisos. **Esta auditoria não é cega.**
- **Horários (UTC, 2026-12-19).** Custódia 13:53; build limpo 13:54:08–14:10:41; congelamento da primeira passagem **14:27:24**; abertura de `SEGUNDA_PASSAGEM/` **14:27:36** (antes disso só bytes, SHA-256, CRC e cobertura de manifestos). Congelamento: `first_pass_freeze.txt` SHA-256 `883c8329b681ec59b43dfcaa77e78cb54dd238c310bdf7bcca0d3e8f7d2cca2c` (103 arquivos), `PRELIMINARY_CONCLUSIONS_first_pass.md` `72a7f45ecd5304ecaa4b53e702b1419c1f19a66adcb9f2a5b82c39cef3b56613`.
- **Somente leitura.** Nenhuma edição no candidato, nenhum commit, push, PR, CI, tag, Release ou DOI. Os originais do construtor e da coordenação ficaram intactos; reparos só nos meus próprios testes, com as tentativas preservadas.
- **O que não fiz.** Não autentiquei a assinatura `gpgsig` do commit. Não consultei o remoto: os fatos remotos do relatório 66-L (branches, PR 63, run 555, Release) foram apenas lidos. Não executei `reconstruir.py` nem `conferir66.py` (li o código; usei leitores próprios).

## 1. Custódia (PASS)

- Transporte `PEDRA66_PARA_QA1.zip`: 10.527.490 B, SHA-256 `7501054b4dd507589adb2b36642758e70736f010fed0e0730186967d4546c204`; 19 arquivos, CRC limpo, manifesto externo 18/18 sem autoinclusão.
- Repositório isolado, sem remoto: S a partir de `BASE/base65.pack`, C a partir do bundle (verifica, exige S, cabeça `refs/heads/stone66` = C). C tem pai único S; árvores raiz `35b4861b…`, `Phase3` `493cf72a…`, `LatticeGauge` `33dd3eba…`. `fsck` limpo.
- **Sete caminhos**, +3.128/−1, todos 100644: seis módulos novos (523/405/518/590/626/465 linhas) e `Phase3/lakefile.toml` (1/1). Diff reconstruído **byte-idêntico** ao distribuído (177.207 B). Os **140 módulos anteriores são idênticos blob a blob**; nenhum outro caminho mudou.
- `lakefile.toml`: os 140 globs anteriores, na mesma ordem, seguidos de `WilsonIncidentGeometry`, `WilsonProductResampling`, `WilsonSingleLinkLaw`, `WilsonSignResponse`, `WilsonBlockLaw`, `WilsonDLRSpec` (146 globs = 146 arquivos).
- Referência de avisos autenticada dentro de S: `docs/audits/stone65/packages/QA1_65_evidence.zip`, 202.047 B, `fe715bd0…0940`, igual byte a byte à minha entrega da 65; manifesto interno 79/79; manifesto da pasta 15/15; pasta idêntica em S e C.

## 2. Execução própria (PASS)

- `lake build` integral a partir de cópia limpa (sem `.lake/build`): **exit 0, 993 s, 146 Built distintos, 0 Replayed, 0 linhas de erro, 0 `sorryAx`**; 146 oleans.
- **Leitor próprio de certidões**: 1.289 saídas, 1.289 nomes distintos (187 multilinha, 26 sem axiomas). **1.017 herdadas**: mesmo nome, módulo, `arquivo:linha:coluna`, ordem dentro do módulo e lista de axiomas que no log autenticado da QA1-65. **272 novas**: 42/31/47/58/57/37 na ordem dos globs, cada uma emitida uma vez, pelo módulo que a declara, na linha do seu comando, na ordem do fonte. Somente subconjuntos de {`propext`, `Classical.choice`, `Quot.sound`}: nas novas, 254 com o trio, 10 `{propext, Quot.sound}`, 1 `{propext}`, 7 vazias.
- **Avisos com multiplicidade**: 114 blocos no meu log, 114 na referência, multiconjunto de blocos completos igual; **0 avisos nos seis módulos novos**; nenhum aviso de dependência.
- **Censo** (convenção do README, sobre os blobs de C): 146 módulos, **50.423** linhas LF, **2.805** linhas de declaração, **1.289** comandos em arquivo, 0 bytes CR. Não somei testes, sonda nem os três comandos do CI.
- **271 × 272.** A regex do README casa 271 linhas nos seis módulos; há 272 nomes. A diferença é `scoped instance instStandardBorelSpaceSign` em `WilsonSignResponse` (57 linhas de regex, 58 declarações, 58 comandos).
- **Higiene** (removedor de comentários próprio): no código dos seis módulos, zero `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `partial`, `extern`, `attribute`, macros ou linter silenciado. `decide` aparece 9 vezes em código (fatos finitos); três `instance` (`instDecidablePredAdm`, `instIsProbabilityMeasurePiLaw`, e o `scoped` dos sinais).
- **Externo próprio** (`v0_certificates`): `#print axioms` e `#check @` dos 272 nomes; listas iguais às do build.

## 3. Testes próprios (primeira passagem)

Dez arquivos fora da árvore, compilados contra os meus oleans: **111 teoremas, 27 definições e 26 exemplos** (soma por arquivo; nomes se repetem entre arquivos). Todos fecham; cada teorema e cada definição tem certidão individual (só subconjuntos do trio). Cada arquivo termina com um traçador próprio que lista as constantes da Pedra 66 alcançadas por cada resultado; é dele que sai a coluna "modalidade" da matriz de declarações: **9 rederivadas, 125 aplicadas, 138 lidas**. "Lida" quer dizer: fonte lido por inteiro e tipo impresso por mim, sem exercício em teste próprio.

Tentativas: quatro rodadas de reparo, todas por erro meu (import do módulo de sinais ausente, `range_one` ambíguo com `open Finset`, um `decide` sobre conjunção, um `omit` errado, um `▸` que não elaborou, uma certidão de definição faltando). Nenhum enunciado próprio foi enfraquecido. O desafio opcional compilou na primeira tentativa. Tudo em `tests/attempts/`.

### Eixo 1 — Incidência: PASS
- A palavra é `U(x,a)·U(x+e_a,b)·U(x+e_b,a)⁻¹·U(x,b)⁻¹` em grupo geral (próprio). Em S₃, com duas permutações que não comutam, trocar os dois primeiros fatores muda a palavra, e tirar o inverso do terceiro fator também (`V1_order`, `V1_inverse`).
- **O que um teste só de sinais não detecta:** ordem dos fatores, inversos e orientação. Em ℤˣ o grupo é abeliano e cada elemento é o próprio inverso; por isso esses três pontos foram fixados em S₃ e não nos sinais.
- `Adm`, seis faces, posições dos quatro elos, estrela de 19 elos (18 vizinhos) conferidos em instâncias por `decide`.
- Elo de costura e L = 2: seis imagens distintas no toro; `wilsonAction_update_sub` aplicado em L = 2.
- **O que falha em L = 1:** as seis faces caem em três plaquetas do toro, cada fibra com duas faces (`V1_L1_collapse`, `V1_L1_fibres`, `V1_L1_not_injOn`), e a energia incidente lida pelo toro conta cada plaqueta duas vezes (`V1_L1_double`, próprio). A hipótese `2 ≤ L` é usada de fato.
- O incremento é local; a ação é global. Lido e aplicado, não rederivado.

### Eixo 2 — Reposição produto: PASS
- **Colisão de índices:** com família não injetiva, `updF e U g (e i) = g i` falha (`V2_collision`). A injetividade é exigida em `updF_apply_of_injective`, `measurePreserving_updF`, `per_updF_eq` e nos passos C/D dos blocos; **não** é exigida em `wilsonAction_updF_sub`.
- **Coordenada negativa:** `qLink 3` leva −1 a 2; com a caixa de raio 2 em L = 3 dois elos distintos colidem e `per_updF_eq` é falsa abaixo de `2d+1` (`V2_reduce`, `V2_below_threshold`). No limiar (d = 1, L = 3) o teorema se aplica.
- **Igualdade local, não de configuração inteira:** fora da caixa a reposição periodizada altera também a cópia do elo (`V2_outside_box`, `V2_not_whole_config`).
- `P` com exterior fixo: fixa o que não lê o bloco e é idempotente, sem hipótese de mensurabilidade (`V2_P_fix`, `V2_P_idem`, próprios).
- **Lei de referência × lei interagente:** `piLaw` e `measurePreserving_updF` falam da medida produto de base. Nada ali afirma independência dos elos sob a lei interagente.

### Eixo 3 — Um elo: PASS
- Sinais dos expoentes: `aW = exp(+β·Hloc)` elimina o peso incidente (`V3_aW_weight`, rederivado sem o teorema do candidato); com o sinal trocado a identidade falha (`V3_wrong_sign`).
- `Z ∈ [exp(−12β), 1]` e `Z > 0` rederivados (`V3_Z_bounds`). `K` fixa funções exteriores e é idempotente (`V3_K_fix`, `V3_K_idem`).
- **D a partir de C**, por conta própria (`V3_D_own`): `∫ f dμ = ∫ K ℓ f dμ` sem usar `integral_eq_integral_K`.
- **Fator exterior:** em β = 0, nos sinais, com multiplicador interior (o próprio indicador de `U ℓ = 1`) a identidade com multiplicador é falsa, 1/2 contra 1/4 (`V3_exterior_needed`). A hipótese `ℓ ∉ t` não é decorativa.
- **Reposição simples × ponderada:** `K ≠ P` para β > 0 (`V3_K_ne_P`); em β = 0 `P` dá 1/2.
- **Hipóteses:** `Regime` + `HasLocalLaw` bastam para as identidades; `Code G` ou `StandardBorelSpace G` só entram para dizer que a medida da 65 existe (`integral_lam_eq_integral_K`, `integral_muInf_eq_integral_K`). `converge`/`transfer` aplicado e lido.

### Eixo 4 — Pato (resposta nos sinais): PASS
- Duas massas, sinal de `d` e normalização rederivados: `K(1_A) = 1/(1+exp(−β·d))` com `d = Hloc(U[ℓ←−1]) − Hloc(U[ℓ←+1])` (`V4_two_masses`, `V4_K_own`, `V4_agrees`); `pK(d) + pK(−d) = 1`.
- Condicionadores finitos têm massa positiva (aplicado). A diferença entre as duas frequências condicionais é `2·pK β 12 − 1`: zero em β = 0, positiva para β > 0, inclusive em β = 1/40000.
- **Regra local errada por alteração explícita da geometria:** apaguei **uma face incidente qualquer** da soma. Em B₊ a regra errada vale 10 (`dBad_on_Bplus`), e a medida a distingue no evento conjunto A ∩ B₊ quando β > 0 (`V4_wrong_rule_detected`); em β = 0 é invisível (`V4_wrong_rule_blind`). Os números 12 e 10 são campos locais, não probabilidades.
- **Sentido da dependência:** provado é que a lei condicional do elo muda entre dois ambientes inteiros (todos + / todos −) e que não lê elos fora da estrela. Não são 18 teoremas de influência individual nem correlação não nula par a par. O desafio opcional acrescenta um caso de um único vizinho.

### Eixo 5 — Blocos: PASS
- `FΛ two` é a **união** dos dois conjuntos incidentes: 11 faces, a face comum uma vez (`V5_FΛ_two`, `V5_cards`, por `decide`, sem o teorema do candidato).
- **Interseção real:** `bW(two 0)·bW(two 1) = bΛ two · exp(−β·h(face comum))` (`V5_weights`). Com o primeiro elo invertido a face comum tem energia 2, e para β > 0 o peso do bloco **não** é o produto dos pesos de um elo (`V5_not_product`); em β = 0 coincidem.
- **Bloco vazio:** `KΛ` é a identidade (`V5_empty`). **Bloco unitário:** `KΛ (one ℓ) = K ℓ` (interface).
- **Limiares:** um bloco na caixa d = 1 no toro L = 3 = 2d+1 tem duas faces distintas com a mesma imagem (`V5_threshold`, `V5_not_injOn_3`); em L = 5 = 2d+3 a injetividade vale (teorema do candidato), e para um elo L = 3 basta. O limiar `2(d+1)+1` é suficiente; não testei se é mínimo e o candidato não o afirma.
- **Para trocar integrais e passar ao limite** (lido): mensurabilidade e cota da função local, injetividade da família, bloco e suporte na caixa, limiar do toro, e a convergência das médias da 64/65 sob `Regime`.
- **De que densidade sai a lei conjunta:** de `bΛ(updF e U g)/ZΛ U` contra a medida produto de base nos elos do bloco. Não é produto de núcleos de um elo, nem amostragem elo a elo repetida.

### Eixo 6 — Núcleo e invariância: PASS
- `ker` é uma medida em Ω; massa um rederivada (`V6_ker_univ`); mensurabilidade aplicada. Aplicação em conjunto: `ker(one ℓ) U {U ℓ = 1} = ofReal(pK β (d ℓ U))`, e o núcleo não lê o valor antigo do elo reposto.
- **Teorema de probabilidade × instância global:** a busca de instância falha; `ker_isProbabilityMeasure` é teorema com `Regime` explícito.
- **Da lei local à invariância, por conta própria:** em eventos locais `μ.bind(ker) B = μ B` (`V6_bind_local`), e a igualdade de medidas pela unicidade da 65 (`V6_bind_eq`), sem `bind_ker_apply`, `hasLocalLaw_bind_ker` nem `bind_ker_eq`. Consequência nova: invariância da integral inferior de toda função mensurável não negativa (`V6_lintegral_inv`).
- **Bochner totalizada × integrabilidade:** `integral_ker` pede só mensurabilidade. É identidade entre duas integrais de Bochner como definidas; não afirma integrabilidade. Lido.
- **Identificação por lei local × unicidade entre soluções DLR:** a unicidade usada é a da 65 (entre medidas com `HasLocalLaw`). Uma solução das identidades DLR não vem com `HasLocalLaw`; a unicidade de Gibbs não está enunciada nem provada.

### Eixo 7 — Exterior real: PASS
- **Fixado em código:** a hipótese sobre E é `MeasurableSet[extσ e] E`. A assinatura impressa mostra só `MeasurableSet E`; um E mensurável apenas na σ-álgebra ambiente é rejeitado pelo elaborador (`v7b`, dois `fail_if_success`).
- Evento exterior explícito como pré-imagem por `restOut` (`V7_ext_of_preimage`, `V7_ext_coord`); o preenchimento é seção da restrição (`V7_section`).
- **Identidade localizada com E não trivial e B interno:** E = "o vizinho `two 1` vale +1", B = "o elo `two 0` vale +1": `μ(E ∩ B) = ∫⁻_E ofReal(pK β (d U)) dμ` (`V7_dlr_sign`).
- **Tentativa de refutar trocando o exterior pela σ-álgebra inteira:** o evento interno não é `extσ`-mensurável (`V7_A_not_ext`); com E interno a identidade do núcleo falha numa configuração (`V7_ker_inter_fails`); e em β = 0 a identidade localizada é **falsa**, 1/2 contra 1/4 (`V7_not_whole_sigma`), embora a invariância simples valha. É por isso que a invariância sozinha não basta.
- **Sem divisão por massa de configuração exterior:** a identidade é integral sobre E; nenhuma razão de massas de um exterior individual aparece.

### Eixo 8 — Consistência: PASS
- **Direção:** bloco pequeno por dentro, grande por fora, `j` do índice pequeno para o grande. Inclusão própria `{two 0} ⊂ {two 0, two 1}` (`V8_proper`, `V8_inclusion_is_proper`).
- Idempotência como caso `j = id`; **reindexação** derivada por mim: mesma imagem ⇒ mesmo operador (`V8_same_range`, `V8_swap`).
- **A leitura invertida é falsa** ("pequeno depois do grande = pequeno"), com contraexemplo nos sinais (`V8_reversed_false`).
- **Independência de μ:** nenhum enunciado de consistência menciona medida na rede; a identidade é pontual, para f mensurável e limitada. Absorção de `P`, quociente de pesos e divisões: lidos (`P_P_of_subset` aplicado; `ratio`, `ratio_updF` lidos).
- **Não é convergência de dinâmica:** nenhum enunciado fala de iteração de núcleos, tempo ou limite.

### Desafio opcional — obtido por inteiro
Com os dois elos perpendiculares de `two`, vizinhança toda positiva, invertendo **só** o sinal do segundo elo e sem remover face alguma:
- o segundo elo pertence a exatamente uma das seis faces do primeiro, a face comum (`shared_only`);
- o campo local do primeiro elo passa de **12** para **8** (`d_on_Cflip`);
- o núcleo dá a +1 a massa `pK β 12` antes e `pK β 8` depois (`V9_pointwise`); iguais (1/2) em β = 0, `pK β 8 < pK β 12` para β > 0;
- **elevado a dois cilindros de massa positiva**, para toda medida com a lei local e 0 ≤ β ≤ 1/40000: as frequências condicionais são `pK β 8` e `pK β 12`, estritamente ordenadas para β > 0 e iguais em β = 0 (`V9_cylinders`, `V9_first_beat`, `V9_silent_at_zero`); instanciado na medida `μsign` em β = 1/40000 (`V9_at_edge`).

Alcance: um vizinho, uma configuração de fundo, modelo de sinais, dentro do regime. Não é teorema geral de influência por vizinho, nem taxa de decaimento. Fica nos testes privados.

## 4. Segunda passagem (aberta após o congelamento)

- **Custódia:** os quatro originais conferem com o manifesto externo. Transporte L 9/9; evidência L 59/59 e controles 15/15; evidência A 284/284 e tentativas 221/221; transporte A 14/14 e 3/3. CRC limpo. Cópias internas (adendo, bundle, diff, seis módulos, lakefile, controles) idênticas às avulsas e ao meu checkout.
- **Seis promoções A→L** (leitor próprio): mesmos 272 nomes na mesma ordem; corpos idênticos salvo **sete pares de linhas**: cinco docstrings "Alvo A/C/D" → "Target A/C/D" e as duas mudanças de registro (`instance` → `scoped instance instStandardBorelSpaceSign`; `instance` → `theorem ker_isProbabilityMeasure`). Cabeçalhos, imports e rodapé de `#print axioms` são da L. Confere com o relatório.
- **Tipos integrais:** o log da minha recompilação privada da sonda (324 `#check @` + 324 certidões) é **byte-idêntico** ao log limpo do integrador da A (170.484 B). Os 272 tipos da matriz A→L coincidem com os meus `#check @` (272/272; meu leitor tinha um artefato na última linha, corrigido e registrado).
- **Matriz A→L:** 272 linhas; linha de declaração, linha da certidão, espécie e axiomas iguais aos meus em 272/272. **Estado da matriz:** a coluna de gates diz "full rebuild (pending at matrix time)" nas 272 linhas — a matriz foi gerada antes do rebuild final; o resultado do rebuild está em `05_rebuild_limpo`, registro separado.
- **Logs do construtor com os meus leitores:** rebuild limpo 146 Built / 0 Replayed do projeto, 0 erros, 1.289 certidões com o mesmo multiconjunto (posição, nome, axiomas) do meu build, 114 blocos de aviso do projeto iguais, 0 nos seis. Build dirigido: 6 Built, 1.412 Replayed (80 do projeto), 917 certidões das quais 272 nos seis, 0 avisos nos seis.
- **Controles reproduzidos em pasta privada contra os meus oleans** (nenhum olean do construtor): `T66L_Tests` rc=0 (52 declarações, difere do `W66_Tests` da A só nos dois imports); `T66L_Sonda` rc=0, 324/324; `T66L_Pontes` **original rc=1**, mesmo erro em P4 que o construtor registrou; **cópia efetiva rc=0**, 8 tipos e 8 certidões no trio, 0 `sorryAx`. Meus quatro logs coincidem com os brutos do construtor após normalizar caminho e linha do invólucro.
- **Reparo de P4:** uma linha (`simp only [] at hs`) mais um comentário, em cópia; enunciado, hipóteses e alvo inalterados. Falha de elaboração não é refutação. Na execução original a certidão de P5 herda `sorryAx` de P4, como esperado; some na cópia efetiva. O mesmo fato (campo 10 com uma face apagada) eu já tinha provado na primeira passagem, de outra forma, sem conhecer a ponte.
- **O que P4–P5 retiram:** uma face incidente efetiva, qualquer das seis, da soma que define o campo. Em P4 o 10 é conclusão, não entrada; P5 mostra que a regra com a face apagada viola a identidade conjunta para 0 < β ≤ 1/40000.
- **Papel de E em P6–P7:** `Neg` (algum elo da sequência `((n+1,0,0,0),0)` vale −1) é evento não local. P6 prova que ele é exterior ao elo da origem; P7 o usa como **o conjunto E sobre o qual se integra**, com B interno. No T10 da A, `Neg` era o evento global B do teste de invariância. São papéis diferentes.
- **As duas afirmações de P8 sobre o mesmo par (V, W) em L = 4:** (i) a ação global muda exatamente 12 ao inverter o elo da origem; (ii) V e W coincidem em toda a estrela do elo distante e o custo de qualquer reposição nesse elo é o mesmo nas duas. A mudança global é real e a regra local distante não a vê.
- **Testes externos × API:** `T66L_Tests` (52), a sonda e as oito pontes estão fora da árvore e fora de C. Não compõem os 272 nem os 1.289.
- **Adendo 66-A-C1:** os cinco grupos conferem com os originais da A (linhas de `converge`/`transfer`, suporte de `isLocal_P`, dois limiares do elo, limiar do bloco, `integral_ker`; 324 comandos reais contra 325 menções; C2 com 3 tipos e 4 certidões; 170.521 − 170.484 = 37 B do invólucro; 4 Built / 98 Replayed; 74 tentativas, 67 com `env.txt`). As precisões prometidas estão nos cabeçalhos de C.
- **`conferir66.py`:** código lido (leitor Python de arquivos locais; não executa Lean nem Git). Não o executei nem me apoiei nele.

A segunda passagem não alterou nenhuma conclusão congelada.

## 5. Delimitação das identidades DLR

O que está provado, sempre sob `Regime β χ` e as instâncias de cada enunciado, para toda medida μ com `HasLocalLaw`:
1. `μ.bind (ker e) = μ` para família finita injetiva `e`;
2. `μ(E ∩ B) = ∫⁻_E ker e U B dμ` para B mensurável e E mensurável em `extσ e`;
3. `KΛ e' (KΛ e f) = KΛ e' f`, pontual, para blocos encaixados e f mensurável limitada, sem medida.

A medida da 65 (`muInf`/`lam`) satisfaz 1 e 2 porque tem a lei local. **Não concluo** unicidade de Gibbs, taxas de mistura, gap espectral nem limite contínuo; o candidato também não os enuncia. Não há identificação com `condExp` da Mathlib nem estrutura `Gibbs`. Fora do regime (β > 1/40000 nos sinais) nada é afirmado.

## 6. Limitações desta auditoria

- 138 das 272 declarações estão na modalidade "lida". Entre elas `A_aW_mul_eq`, `A_aΛ_mul_eq`, `wilsonAction_updF_sub`, `updF_updF_of_subset` e `ratio_updF`: confio no compilador e na leitura, não em rederivação.
- O traçador marca "aplicada" pela presença no fecho dos meus resultados (tipos e valores); não mede quanto do enunciado foi exercitado.
- Meus contraexemplos são instâncias (uma caixa, um toro, o modelo de sinais). Mostram que as hipóteses são usadas, não que são mínimas.
- Igualdade de tipos entre A e L é textual (log idêntico), não igualdade de termos.

## 7. Veredito por eixo

| Eixo | Veredito |
|---|---|
| Custódia e reconstrução | PASS |
| Build limpo, certidões, avisos, censo | PASS |
| 1 Incidência | PASS |
| 2 Reposição produto | PASS |
| 3 Um elo | PASS |
| 4 Pato | PASS |
| 5 Blocos | PASS |
| 6 Núcleo e invariância | PASS |
| 7 Exterior real | PASS |
| 8 Consistência | PASS |
| Desafio opcional | obtido (pontual e em dois cilindros de massa positiva) |
| Segunda passagem | PASS |
| **Global** | **PASS NO ESCOPO** |

## 8. Achados

**Defeitos:** nenhum.

**Imprecisões documentais**
- D-1. Docstring de `measure_inter_eq_integral_K` (`WilsonSingleLinkLaw.lean:441-442`) escreve `μ (A ∩ B) = ofReal (∫ …)`; o enunciado é `(μ (A ∩ B)).toReal = ∫ …`. Mesmo conteúdo, forma diferente.
- D-2. Relatório 66-L §5, "146 Built distintos / 0 Replayed": vale para os módulos do projeto. O log do rebuild limpo do construtor tem 1.332 Replayed de dependências (com seus avisos); o leitor dele diz corretamente "Replayed LatticeGauge: 0".
- D-3. A matriz A→L registra o rebuild integral como pendente; quem a ler sozinha não vê o resultado final.

**Observações**
- O-1. Nomes: `W66.P` (operador de reposição) convive com `LocalLimit.P` (probabilidade); `W66.range_one` colide com `Finset.range_one` sob `open Finset`. Custou-me três tentativas.
- O-2. `WilsonDLRSpec` não importa `WilsonSignResponse`; o módulo de sinais é folha.
- O-3. Idempotência de `P` e de `KΛ` vale sem mensurabilidade nem cota (testes próprios); o teorema de consistência as pede porque a inclusão própria usa Fubini.
- O-4. Os seis cabeçalhos não trazem identificador de modelo ("Claude Code (constructor instance)"); os da 65 trazem. O construtor registrou a divergência para decisão da coordenação.
- O-5. README em C é idêntico ao de S (descreve a Versão 65); não está entre os sete caminhos.

**Limites do modelo:** tudo condicionado a `Regime`; identidades para medidas com a lei local da 65; modelo de sinais como testemunha; sem unicidade, mistura, gap ou contínuo.

## 9. Entregáveis

`RELATORIO_66-QA1.md`, `66_QA1_DECLARATION_MATRIX.tsv` (272 linhas de dados), `66_QA1_TEST_MATRIX.tsv` (164 linhas de testes próprios, iguais às congeladas, mais 4 linhas de reprodução dos controles da segunda passagem, marcadas como não próprias), `QA1_66_evidence.zip` (manifesto interno `SHA256SUMS_66-QA1.txt`, cobertura exata, sem autoinclusão, com cópias idênticas dos três avulsos). Bytes e SHA-256 na mensagem de entrega.

**HARD STOP no C auditado.** Nada foi alterado, commitado, enviado ou publicado; a Pedra 67 não foi iniciada. Devolvido apenas a Ju.
