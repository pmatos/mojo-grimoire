struct A:
    var b: Bool
    var n: Int

    def __init__(out self, b: Bool, n: Int):
        self.b = b
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var x = A(False, 1)
    var y = A(True, 2)
    if x.b:
        print(y.n)
    print("end")
