@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int

def take(var arr: Array[S, 2]):
    print("take")

def main():
    var arr: Array[S, 2] = [S(1), S(2)]
    take(arr^)
    ref r = arr[0]
    print("end")
