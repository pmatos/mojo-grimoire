struct C(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def get(self, ref a: Int) -> Int:
        return a + self.n

def main():
    var c = C(1)
    var b = True
    print(c.get(b))
