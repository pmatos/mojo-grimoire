@fieldwise_init
struct R(Movable):
    var a: Array[S, 2]

    def __init__(out self, var a: Array[S, 2]):
        self.a = a^


@fieldwise_init
struct S(Movable):
    var b: Array[R, 2]


def main():
    pass
