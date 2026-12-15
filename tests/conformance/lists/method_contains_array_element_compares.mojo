@fieldwise_init
struct C(Copyable, Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("ceq", self.x, other.x)
        return self.x == other.x

@fieldwise_init
struct A(Equatable, Movable):
    var al: Array[List[C], 1]
    var la: List[Array[C, 1]]

def main():
    var a = A([[C(1)]], [[C(2)]])
    var las: List[Array[C, 1]] = [[C(3)], [C(4)]]
    var lls: List[List[C]] = [[C(5)], [C(6)]]
    print(las.__contains__(las[1]))
