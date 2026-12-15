@fieldwise_init
struct Q(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x

@fieldwise_init
struct C(Copyable, Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("ceq", self.x, other.x)
        return self.x == other.x

@fieldwise_init
struct P(Equatable, Movable):
    var ll: List[List[Q]]

@fieldwise_init
struct D(Equatable, Movable):
    var ll: List[List[C]]

def main():
    var a = P([[Q(1)], [Q(2)]])
    var b = P([[Q(1)], [Q(3)]])
    var cs: List[C] = [C(1), C(2)]
    var css: List[List[C]] = [[C(1)], [C(2)]]
    var d = D([[C(1)], [C(2)]])
    var qs: List[Q] = [Q(1)]
    print(css.__contains__(css[1]))
