struct P(Copyable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x


def total(a: Array[Int, 3]) -> Int:
    return a.__len__() + a.__getitem__(2)


def main():
    var a = [1, 2, 3]
    var b = [True, False]
    var c = [[1, 2], [3, 4], [5, 6], [7, 8]]
    var d = [P(1), P(2)]
    print(a.__len__(), b.__len__(), c.__len__(), d.__len__())
    print(c[0].__len__(), total(a))
