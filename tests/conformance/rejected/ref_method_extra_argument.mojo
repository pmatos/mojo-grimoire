struct Pair(Movable):
    var a: Int
    var b: Int

    def __init__(out self, a: Int, b: Int):
        self.a = a
        self.b = b

    def first(self) -> Int:
        return self.a

def main():
    var p = Pair(1, 2)
    ref r = p.first(3)
    print(r)
