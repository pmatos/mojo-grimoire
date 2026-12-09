@fieldwise_init
struct C(Movable):
    var n: Int
    def bump(mut self):
        self.n += 1

def main():
    var c = C(1)
    C.bump(c)
    C.bump(c)
    print(c.n)
