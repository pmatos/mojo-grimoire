@fieldwise_init
struct Q(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x

    def __ne__(self, other: Self) -> Bool:
        print("ne", self.x, other.x)
        return self.x != other.x

@fieldwise_init
struct R(Equatable, Movable):
    var l: List[Q]

@fieldwise_init
struct P(Equatable, Movable):
    var n: Int
    var r: R
    var p: List[Q]
    var ll: List[List[Q]]

def main():
    var a = P(1, R([Q(5)]), [Q(1), Q(3)], [[Q(7)]])
    var b = P(1, R([Q(5)]), [Q(1), Q(3)], [[Q(7)]])
    ref c = a
    print(c == a)
