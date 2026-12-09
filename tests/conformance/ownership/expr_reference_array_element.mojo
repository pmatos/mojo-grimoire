struct P(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v
        print("mk", v)

    def __deinit__(deinit self):
        print("drop", self.v)


def at(ref a: Array[P, 2]) -> ref [a] P:
    return a[0]


def main():
    var arr = [P(1), P(2)]
    at(arr)
    print("x")
    print(arr[0].v)
