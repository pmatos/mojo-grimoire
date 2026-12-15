struct A(Movable, Comparable):
    var f0: Array[B, 2]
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
    var f0: Array[B, 2]
    def __del__(deinit self):
        pass

def main():
    print(1)
