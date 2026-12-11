@fieldwise_init
struct P(TrivialRegisterPassable, ImplicitlyCopyable):
    var v: Int

def main():
    var xs: List[P] = [P(1), P(2)]
    xs.resize(3, xs[0])
    print(len(xs), xs[2].v)
