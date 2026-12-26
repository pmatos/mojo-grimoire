def main() raises:
    var a = 1
    var b = 2
    var p = Pointer(to=b)

    def c(q__c: Pointer[mut=True, Int, _]) {mut}:
        a += p[]
        q__c[] += 1

    c(Pointer(to=a))
    print(a, b)
