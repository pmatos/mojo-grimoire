@fieldwise_init
struct S(Copyable):
    var v: Int

def main():
    var xs: List[S] = [S(1), S(2)]
    var y = xs.unsafe_get([1])
    print(y.v)
