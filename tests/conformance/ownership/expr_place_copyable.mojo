struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del T", self.n)


def main():
    var a = T(1)
    a
    print("mid")
    print(a.n)
