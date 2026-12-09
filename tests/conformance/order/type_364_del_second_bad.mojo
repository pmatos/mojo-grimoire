struct A(Movable):
    var x: Int

    def __del__(deinit self):
        pass

    def __deinit__(imm self):
        pass

def main():
    print(1)
