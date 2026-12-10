@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

def main():
    var xs: List[S] = [S(1)]
    var s = xs.__getitem__(0)
    print(s.x)
