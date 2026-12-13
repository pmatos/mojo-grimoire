# #1272: a fieldwise initializer builds its result in the destination.
struct X(Movable):
    var bs: List[Y]

    def __init__(out self):
        self.bs = List[Y]()

    def __deinit__(deinit self):
        pass


@fieldwise_init
struct Y(Movable):
    var x: X


def main():
    var x = X()
    x.bs.append(Y(X()))
    x.bs[0] = Y(x^)
    print(1)
