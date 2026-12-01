@fieldwise_init
struct S(Movable):
    var x: List[Int]

def main():
    var s = S([1])
    print(s.x(2))
