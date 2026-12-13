@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


def main():
    var List = P(5)
    var x: List[Int]
    print(List.x)
