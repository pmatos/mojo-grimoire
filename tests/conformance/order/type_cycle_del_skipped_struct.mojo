struct A(Movable):
    var f0: Array[B, 2]
    var f1: Array[A, 2]

struct B(Movable):
    var f0: Array[B, 2]
    def __del__(deinit self):
        pass
def main():
    print(1)
