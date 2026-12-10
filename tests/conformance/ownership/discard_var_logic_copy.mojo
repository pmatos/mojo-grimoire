struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del T", self.n)
    def __add__(self, o: T) -> T:
        print("add")
        return T(self.n + o.n)
    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0


def main():
    var a = T(1)
    var b = T(2)
    var _ = a and b
    print("mid")
    print(a.n, b.n)
