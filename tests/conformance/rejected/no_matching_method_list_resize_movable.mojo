@fieldwise_init
struct S(Movable):
    var v: Int

def main():
    var xs: List[S] = [S(1)]
    xs.resize(3, S(9))
    print(len(xs))
