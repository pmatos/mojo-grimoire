struct A(ImplicitlyCopyable, Comparable):
    var f0: B
    def __eq__(self, other: Self) -> Bool:
        return True
    def __ne__(self, other: Self) -> Bool:
        return True
    def __gt__(self, other: Self) -> Bool:
        return True
    def __le__(self, other: Self) -> Bool:
        return True
    def __ge__(self, other: Self) -> Bool:
        return True

struct B(Movable):
    var x: Int

def main():
    print(1)
