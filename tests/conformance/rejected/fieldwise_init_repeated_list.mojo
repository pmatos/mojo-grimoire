@fieldwise_init
struct S:
    var xs: List[Int]
    def __init__(out self, var xs: List[Int]):
        self.xs = List[Int]()

def main():
    var s = S(List[Int]())
    print(len(s.xs))
