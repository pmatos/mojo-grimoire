struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del M", self.n)
    def __bool__(self) -> Bool:
        return self.n > 0


def f(mut r: M):
    var _ = r^
    print(r.n)


def main():
    var a = M(1)
    f(a)
    print("end")
