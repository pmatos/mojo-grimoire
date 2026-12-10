struct C(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def bump(mut self, mut a: Int, b: Int):
        a += b

def main():
    var c = C(1)
    var b = True
    c.bump(b, 1)
    print(b)
