@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var n: Int


def main():
    var t = T(1)
    var q = List[Array[T, 1]]([[t], [t^]])
    print(q[0][0].n, q[1][0].n)
