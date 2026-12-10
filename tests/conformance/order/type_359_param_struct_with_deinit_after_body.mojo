def g(x: Array[Pair, 1]):
    var b: Bool = 5
    print(b)

struct Pair(Movable):
    var halves: Array[Pair, 2]

    def __deinit__(deinit self):
        pass

def main():
    print(1)
