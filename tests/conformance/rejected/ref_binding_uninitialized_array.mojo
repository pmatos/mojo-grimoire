@fieldwise_init
struct S(ImplicitlyCopyable):
    var id: Int

def main():
    var arr: Array[S, 2]
    ref r = arr[0]
    print("end")
