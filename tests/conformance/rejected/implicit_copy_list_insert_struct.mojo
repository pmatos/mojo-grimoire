@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def main():
    var xs: List[S] = [S(1)]
    var s = S(3)
    xs.insert(0, s)
    print(len(xs))
