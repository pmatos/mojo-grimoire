@fieldwise_init
struct C(Movable):
    var n: Int
    def bump(mut self):
        self.n += 1

def main():
    C.bump(C(1))
