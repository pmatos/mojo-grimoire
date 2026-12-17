struct X(Copyable):
    var xs: List[X]
    var ys: List[List[X]]

    def __init__(out self):
        self.xs = List[X]()
        self.ys = List[List[X]]()

    def __deinit__(deinit self):
        pass


def main():
    var x = X()
    x.xs.append(X())
    x.ys.append(List[X]())
    x.xs[0].xs = [x^]
    print(1)
