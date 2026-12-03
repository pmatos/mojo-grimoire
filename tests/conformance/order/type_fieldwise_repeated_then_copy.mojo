@fieldwise_init
struct S(Copyable):
    var x: Int
    var s: U
    def __init__(out self, x: Int, var s: U):
        self.x = 7
        self.s = s^

struct U:
    var v: Int
    def __init__(out self):
        self.v = 0

def main():
    print(1)
