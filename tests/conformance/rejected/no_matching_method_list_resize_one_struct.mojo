@fieldwise_init
struct S(Copyable):
    var v: Int

def main():
    var xs: List[S] = [S(1)]
    xs.resize(2)
