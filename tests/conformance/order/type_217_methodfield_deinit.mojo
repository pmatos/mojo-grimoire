@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    def x(self):
        pass
    def __deinit__(deinit self):
        pass

def main():
    print(1)
