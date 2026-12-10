struct C(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def bump(self, mut a: Int):
        a += self.n

def main():
    var c = C(1)
    var b = True
    c.bump(b)
    print(b)
